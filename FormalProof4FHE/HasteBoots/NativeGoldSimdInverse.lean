module
public import FormalProof4FHE.HasteBoots.NativeGoldSimd
public import FormalProof4FHE.HasteBoots.NativeGoldNttInverse

@[expose] public section

/-! Goldilocks inverse kernels in the locked concrete-ntt source. Each
stage uses the same input and output shuffles as the forward kernel.
The difference is multiplied after subtraction. The inverse visits
small strides first and halves the twiddle offset before each stage. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSimdInverse

open NativeGoldSolinas (Word raw canonical)
open NativeGoldSimd (Backend route route_exact scalar add sub mul add_exact sub_exact mul_exact)
open NativeGoldNttInverse (invEntry invStage invBreadth invDepth stored normalize word)
open ConcreteNTTGoldTable (Table newTable)
open NativeFields (Goldilocks goldilocksModulus)

def difference (cpu : Backend) (a b : Word) : Word :=
  ⟨sub cpu a.val b.val,by rw [sub_exact]; exact Fin.isLt _⟩

theorem difference_exact (cpu : Backend) (a b : Word) :
    difference cpu a b = NativeGoldSolinas.sub a b := Fin.ext (sub_exact cpu a b)

def butterfly (cpu : Backend) (a b w : Word) : Word × Word :=
  (⟨add cpu a.val b.val,by rw [add_exact]; exact Fin.isLt _⟩,
   ⟨mul (difference cpu a b) w,by rw [mul_exact]; exact Fin.isLt _⟩)

theorem butterfly_exact (cpu : Backend) (a b w : Word) :
    butterfly cpu a b w = (NativeGoldSolinas.add a b,
      NativeGoldSolinas.mul (NativeGoldSolinas.sub a b) w) := by
  exact Prod.ext (Fin.ext (add_exact cpu a b)) (Fin.ext (by
    change mul (difference cpu a b) w = _
    rw [difference_exact,mul_exact]))

def cell (cpu : Backend) (r start : ℕ) (tw data : List Word) (i : ℕ) :=
  let addr := route cpu r i
  let pair := butterfly cpu (data[addr.left]?.getD 0) (data[addr.right]?.getD 0)
    (tw[start+addr.group]?.getD 0)
  if addr.plus then pair.1 else pair.2

def stage (cpu : Backend) (log r start : ℕ) (tw data : List Word) :=
  (List.range (2^log)).map (cell cpu r start tw data)

theorem stage_exact (cpu : Backend) (log r start : ℕ) (tw data : List Word) :
    stage cpu log r start tw data = invStage log r start tw data := by
  unfold stage invStage
  apply List.map_congr_left
  intro i _
  simp only [cell,route_exact,scalar,butterfly_exact,decide_eq_true_eq,invEntry]

def breadth (cpu : Backend) (log : ℕ) (tw : List Word) :
    ℕ → ℕ → ℕ → List Word → List Word
  | 0, _, _, data => data
  | left+1, r, offset, data =>
    let next := offset/2
    breadth cpu log tw left (r+1) next (stage cpu log r next tw data)

theorem breadth_exact (cpu : Backend) (log depth half : ℕ) (tw data : List Word)
    (left r : ℕ) (count : r+left = log) :
    breadth cpu log tw left r (2^left*(2^depth+half)) (invBreadth log depth half tw r data) =
      invBreadth log depth half tw log data := by
  induction left generalizing r with
  | zero =>
    have eq : r = log := by omega
    rw [eq,breadth]
  | succ left ih =>
    have step : 2^(left+1)*(2^depth+half)/2 = 2^left*(2^depth+half) := by
      rw [pow_succ',Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide)]
    have start : 2^(log-(r+1))*2^depth + half*2^(log-(r+1)) = 2^left*(2^depth+half) := by
      rw [show log-(r+1) = left by omega]; ring
    have next := ih (r+1) (by omega)
    rw [invBreadth] at next
    simp only [start] at next
    rw [breadth,step,stage_exact]
    exact next

def depthFirst (cpu : Backend) : (log depth half : ℕ) → List Word → List Word → List Word
  | 0, _, _, _, data => data
  | log+1, depth, half, tw, data =>
    let start := 2^depth + half
    if 2^(log+1) ≤ 1024 then breadth cpu (log+1) tw (log+1) 0 (2^(log+1)*start) data
    else
      let a := depthFirst cpu log (depth+1) (half*2) tw (data.take (2^log))
      let b := depthFirst cpu log (depth+1) (half*2+1) tw (data.drop (2^log))
      stage cpu (log+1) log start tw (a ++ b)

theorem depth_exact (cpu : Backend) (log depth half : ℕ) (tw data : List Word) :
    depthFirst cpu log depth half tw data = invDepth log depth half tw data := by
  induction log generalizing depth half data with
  | zero => rfl
  | succ log ih =>
    have cutoff : 2^(log+1) ≤ 1024 ↔ log+1 ≤ 10 :=
      Nat.pow_le_pow_iff_right (by decide : 1 < 2) (m := 10) (n := log+1)
    rw [depthFirst,invDepth]
    simp only [cutoff]
    split
    · exact breadth_exact cpu (log+1) depth half tw data (log+1) 0 (by omega)
    · rw [ih,ih,stage_exact]

open ConcreteNTTTwiddleIndices (opposite opposite_lt opposite_involutive)
open NativeGoldNtt (reverse reverse_bound)
open NativeGoldNttTwiddles (reverse_involution)
open NativeGoldNttInverse (word_reverse width_bound)

variable {n : ℕ} {t : Table} (built : newTable n = .created t)

include built in
theorem plan_sizes :
    4 ≤ n ∧ 2*2^n < (2:ℕ)^64 ∧ t.plan.inverseTwiddle.size = 2^n := by
  obtain ⟨s,hs,_⟩ := ConcreteNTTGoldPlan.origin _ _ (ConcreteNTTGoldTable.origin _ _ built).1
  have dom := ConcreteNTTConstructedTwiddles.goldilocks_prefix_domain _ _
    (ConcreteNTTConstructedTwiddles.goldilocks_origin _ _ hs)
  exact ⟨dom.1,dom.2.2.1,(ConcreteNTTGoldTable.plan_certified _ _ built).inverseLength⟩

-- The initial twiddle cursor can be past the end. The code halves
-- it before reading. Bound both the initial u64 and every actual read.
include built in
theorem stage_layout (cpu : Backend) (log depth half r : ℕ) (total : log+depth = n)
    (node : half < 2^depth) (before : r < log) (i : Fin (2^log)) :
    let cursor := 2^log * 2^depth + half * 2^log
    let m := 2^(log-(r+1))
    let addr := route cpu r i.val
    cursor < 2^64 ∧ addr.left < 2^log ∧ addr.right < 2^log ∧
      m*2^depth + half*m + addr.group < t.plan.inverseTwiddle.size := by
  obtain ⟨_,fits,len⟩ := plan_sizes built
  have upper : half*2^log < 2^n := by
    rw [← total,Nat.add_comm,pow_add]
    exact Nat.mul_lt_mul_of_pos_right node (by positivity)
  have bound : 2^log*2^depth + half*2^log < 2^64 := by
    rw [← pow_add,total]
    omega
  have pair := NativeGoldNtt.pair_addresses log r before i
  have tw := NativeGoldNtt.twiddle_address log r depth half before node i
  rw [total] at tw
  simp only [route_exact,scalar,len]
  exact ⟨bound,pair.1,pair.2,tw⟩

-- Every physical slot is occupied by a canonical word. This checks
-- the opposite-exponent address before the bit-reversal permutation.
include built in
theorem stored_words :
    (stored t).map raw = t.plan.inverseTwiddle.toList := by
  obtain ⟨s,hs,plan⟩ := ConcreteNTTGoldPlan.origin _ _ (ConcreteNTTGoldTable.origin _ _ built).1
  have len := (ConcreteNTTGoldTable.plan_certified _ _ built).inverseLength
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 2^n
  · let k := opposite (2^n) (reverse n i)
    have hk : k < 2^n := opposite_lt _ _ (by positivity)
    obtain ⟨_,inv,_,read,_,bound⟩ :=
      ConcreteNTTConstructedTwiddles.goldilocks_canonical_tables n s hs k hk
    have addr : ConcreteNTTTwiddleIndices.inverse n k = i := by
      rw [ConcreteNTTTwiddleIndices.inverse,word_reverse _ _ (width_bound built),
        opposite_involutive _ _ (reverse_bound _ _),reverse_involution _ _ hi]
    rw [addr] at read
    have entry : t.plan.inverseTwiddle[i]? = some inv := by rw [plan]; exact read
    simp only [stored,List.getElem?_map,Array.getElem?_toList,entry,Option.map_some]
    exact congrArg some (Fin.ext (ZMod.val_natCast_of_lt bound))
  · rw [List.getElem?_eq_none (by simp only [stored,List.length_map,Array.length_toList,len]; omega),
        List.getElem?_eq_none (by rw [Array.length_toList,len]; omega)]

include built in
theorem scale_word :
    raw (word (t.plan.nInverse.val : Goldilocks)) = t.plan.nInverse :=
  Fin.ext (ZMod.val_natCast_of_lt (ConcreteNTTGoldTable.plan_certified _ _ built).inverseCanonical)

theorem canonical_raw : canonical ∘ raw = id := by
  funext x
  apply Fin.ext
  change NativeFieldRepresentation.goldCanonical (raw x) = x.val
  exact ite_eq_right (Nat.not_le.mpr x.isLt)

-- Goldilocks uses the scalar normalization loop on both vector paths.
def run (cpu : Backend) (log : ℕ) (table : Table) (xs : List Word) :=
  let results := depthFirst cpu log 0 0 (table.plan.inverseTwiddle.toList.map canonical) xs
  results.map (fun x => NativeGoldSolinas.mul x (canonical table.plan.nInverse))

include built in
theorem run_exact (cpu : Backend) (xs : List Word) :
    run cpu n t xs = NativeGoldNttInverse.run n t xs := by
  have scale := congrArg canonical (scale_word built)
  have back (x : Word) : canonical (raw x) = x := congrFun canonical_raw x
  rw [back] at scale
  rw [run,depth_exact,← stored_words built,List.map_map,canonical_raw,List.map_id,← scale]
  rfl

include built in
theorem inverse_exact (cpu : Backend) (w : WhirVirtualNTT.Slot n → Goldilocks) :
    run cpu n t (NativeGoldNttInverse.encode w) =
      NativeGoldNttInverse.encode (WhirVirtualNTT.baseInverse t w) := by
  rw [run_exact built,NativeGoldNttInverse.inverse_exact built]

end FormalProof4FHE.HasteBoots.NativeGoldSimdInverse
