module
public import FormalProof4FHE.HasteBoots.NativeGoldNtt

@[expose] public section

/-! Lane semantics of concrete-ntt's AVX2 and AVX-512 Goldilocks forward
kernels. Unsigned 64-bit wrapping arithmetic, shuffles of adjacent 32-bit
halves and unsigned compares are modeled by their mathematical operations. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSimd

open NativeFields (goldilocksModulus)
open NativeFieldRepresentation (GoldWord radix wordModulus)
open NativeGoldArithmetic (WideWord low highHigh highLow mulWide)
open NativeGoldSolinas (Word raw)

-- The low half is formed independently from the carries for the high half.
def widening (x y : GoldWord) : ℕ × ℕ :=
  let ll := (x.val % radix) * (y.val % radix)
  let lh := (x.val % radix) * (y.val / radix)
  let hl := (x.val / radix) * (y.val % radix)
  let hh := (x.val / radix) * (y.val / radix)
  let tmp := (lh + ll / radix) % wordModulus
  let mid2 := (hl + tmp % radix) % wordModulus
  let hi := (hh + tmp / radix) % wordModulus
  let prodHi := (hi + mid2 / radix) % wordModulus
  let prodLo := (((lh + hl) % wordModulus * radix) % wordModulus + ll) % wordModulus
  (prodLo,prodHi)

private theorem limb (a b : ℕ) (ha : a < radix) (hb : b < radix) :
    a*b ≤ 18446744065119617025 :=
  Nat.mul_le_mul (show a ≤ 4294967295 by unfold radix at ha; omega)
    (show b ≤ 4294967295 by unfold radix at hb; omega)

private theorem expand (x y : ℕ) :
    x*y = x%radix*(y%radix) + (x%radix*(y/radix)+x/radix*(y%radix))*radix +
      x/radix*(y/radix)*wordModulus := by
  calc
    _ = (x%radix+radix*(x/radix))*(y%radix+radix*(y/radix)) := by
      rw [Nat.mod_add_div,Nat.mod_add_div]
    _ = _ := by unfold radix wordModulus; ring

theorem widening_exact (x y : GoldWord) :
    widening x y = (low (mulWide x y), (mulWide x y).val / wordModulus) := by
  have hx := x.isLt
  have hy := y.isLt
  have xl : x.val % radix < radix := Nat.mod_lt _ (by decide)
  have yl : y.val % radix < radix := Nat.mod_lt _ (by decide)
  have xh : x.val / radix < radix := by unfold radix; omega
  have yh : y.val / radix < radix := by unfold radix; omega
  have a := limb _ _ xl yl
  have b := limb _ _ xl yh
  have c := limb _ _ xh yl
  have d := limb _ _ xh yh
  have eq := expand x.val y.val
  unfold widening low mulWide
  dsimp only
  unfold wordModulus radix at *
  apply Prod.ext
  · simp only [Nat.mod_add_mod,Nat.mod_mul_mod]
    omega
  · omega

inductive Backend where
  | avx2
  | avx512
  deriving DecidableEq

def Backend.width : Backend → ℕ
  | .avx2 => 4
  | .avx512 => 8

-- AVX2 selects on a strict greater-than mask. AVX-512 uses the
-- complementary greater-or-equal mask and reverses the sources.
def add (cpu : Backend) (a b : ℕ) : ℕ :=
  let negB := (goldilocksModulus + wordModulus - b) % wordModulus
  let sum := (a+b) % wordModulus
  let diff := (a+wordModulus-negB) % wordModulus
  match cpu with
  | .avx2 => if negB > a then sum else diff
  | .avx512 => if a ≥ negB then diff else sum

def sub (cpu : Backend) (a b : ℕ) : ℕ :=
  let negB := (goldilocksModulus + wordModulus - b) % wordModulus
  let sum := (a+negB) % wordModulus
  let diff := (a+wordModulus-b) % wordModulus
  match cpu with
  | .avx2 => if b > a then sum else diff
  | .avx512 => if a ≥ b then diff else sum

theorem add_exact (cpu : Backend) (x y : Word) :
    add cpu x.val y.val = (NativeGoldSolinas.add x y).val := by
  have hx := x.isLt
  have hy := y.isLt
  cases cpu <;> unfold add NativeGoldSolinas.add NativeGoldSolinas.addRaw <;>
    dsimp only <;> unfold goldilocksModulus wordModulus at * <;> split_ifs <;> omega

theorem sub_exact (cpu : Backend) (x y : Word) :
    sub cpu x.val y.val = (NativeGoldSolinas.sub x y).val := by
  have hx := x.isLt
  have hy := y.isLt
  cases cpu <;> unfold sub NativeGoldSolinas.sub NativeGoldSolinas.subRaw <;>
    dsimp only <;> unfold goldilocksModulus wordModulus at * <;> split_ifs <;> omega

-- The high and low masks split the high lane at bit 32. Both
-- implementations use ANDNOT(product > result, p > result).
def reduce (lo hi : ℕ) : ℕ :=
  let mid := hi % radix
  let upper := (hi - mid) / radix
  let diff := (lo + wordModulus - upper) % wordModulus
  let low2 := if upper > lo then (diff + goldilocksModulus) % wordModulus else diff
  let product := ((mid * radix) % wordModulus + wordModulus - mid) % wordModulus
  let result := (low2 + product) % wordModulus
  if ¬ product > result ∧ goldilocksModulus > result then result
  else (result + wordModulus - goldilocksModulus) % wordModulus

theorem reduce_exact (z : WideWord) :
    reduce (low z) (z.val / wordModulus) = NativeGoldSolinas.reduceRaw z := by
  have mask : (z.val / wordModulus - highLow z) / radix = highHigh z := by
    unfold highLow highHigh radix wordModulus
    omega
  have shift : ((highLow z * radix) % wordModulus + wordModulus - highLow z) % wordModulus =
      NativeGoldSolinas.product z := by
    have h : highLow z < radix := Nat.mod_lt _ (by decide)
    unfold NativeGoldSolinas.product
    unfold wordModulus radix at *
    omega
  unfold reduce
  dsimp only
  unfold highLow at mask shift
  rw [mask,shift]
  unfold NativeGoldSolinas.reduceRaw NativeGoldSolinas.low2
  dsimp only
  split_ifs <;> omega

def mul (a b : Word) : ℕ :=
  let (lo,hi) := widening (raw a) (raw b)
  reduce lo hi

theorem mul_exact (a b : Word) : mul a b = (NativeGoldSolinas.mul a b).val := by
  rw [mul,widening_exact]
  exact reduce_exact _

def butterfly (cpu : Backend) (a b w : Word) : ℕ × ℕ :=
  let bw := mul b w
  (add cpu a.val bw,sub cpu a.val bw)

theorem butterfly_exact (cpu : Backend) (a b w : Word) :
    butterfly cpu a b w =
      ((NativeGoldSolinas.add a (NativeGoldSolinas.mul b w)).val,
       (NativeGoldSolinas.sub a (NativeGoldSolinas.mul b w)).val) := by
  simp only [butterfly,mul_exact,add_exact,sub_exact]

-- Concatenate the two input registers. Each row lists the source
-- indices of interleave{1,2,4} in prime64.rs, in register order.
def shuffle : Backend → ℕ → List ℕ
  | .avx2, 1 => [0,4,2,6,1,5,3,7]
  | .avx2, 2 => [0,1,4,5,2,3,6,7]
  | .avx512, 1 => [0,8,2,10,4,12,6,14,1,9,3,11,5,13,7,15]
  | .avx512, 2 => [0,1,8,9,4,5,12,13,2,3,10,11,6,7,14,15]
  | .avx512, 4 => [0,1,2,3,8,9,10,11,4,5,6,7,12,13,14,15]
  | _, _ => []

def permute : Backend → ℕ → List ℕ
  | .avx2, 1 => [0,2,1,3]
  | .avx2, 2 => [0,0,1,1]
  | .avx512, 1 => [0,4,1,5,2,6,3,7]
  | .avx512, 2 => [0,0,2,2,1,1,3,3]
  | .avx512, 4 => [0,0,0,0,1,1,1,1]
  | _, _ => []

structure Addr where
  left : ℕ
  right : ℕ
  group : ℕ
  plus : Bool
  deriving DecidableEq

def scalar (t i : ℕ) : Addr :=
  let g := i/(2*t)
  let a := g*(2*t)+i%t
  ⟨a,a+t,g,decide (i/t%2 = 0)⟩

-- Trace an output through the final interleave, both input registers
-- and the twiddle permutation. An invalid read uses an out-of-range
-- sentinel so it cannot silently select lane zero.
def packed (cpu : Backend) (t i : ℕ) : Addr :=
  let w := cpu.width
  let src := fun j => (shuffle cpu t)[j]?.getD (2*w)
  let output := src i
  let lane := output % w
  ⟨src lane,src (w+lane),(permute cpu t)[lane]?.getD w,decide (output < w)⟩

theorem packed_exact (cpu : Backend) (r i : ℕ) (small : 2^r < cpu.width)
    (inside : i < 2*cpu.width) :
    (shuffle cpu (2^r))[i]?.isSome = true ∧ packed cpu (2^r) i = scalar (2^r) i := by
  have width : cpu.width ≤ 8 := by cases cpu <;> decide
  have bound : r < 3 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (show 2^r < 2^3 by omega)
  have all : ∀ b : Backend, ∀ j : Fin 3, ∀ k : Fin 16, 2^j.val < b.width → k.val < 2*b.width →
      (shuffle b (2^j.val))[k.val]?.isSome = true ∧
      packed b (2^j.val) k.val = scalar (2^j.val) k.val := by
    intro b
    cases b <;> decide +kernel
  exact all cpu ⟨r,bound⟩ ⟨i,by omega⟩ small inside

def route (cpu : Backend) (r i : ℕ) : Addr :=
  let t := 2^r
  let w := cpu.width
  if t < w then
    let block := i/(2*w)
    let localAddr := packed cpu t (i%(2*w))
    ⟨block*(2*w)+localAddr.left,block*(2*w)+localAddr.right,
      block*(w/t)+localAddr.group,localAddr.plus⟩
  else
    let g := i/(2*t)
    let j := i%t
    let a := g*(2*t)+(j/w*w+j%w)
    ⟨a,a+t,g,decide (i/t%2 = 0)⟩

theorem route_exact (cpu : Backend) (r i : ℕ) :
    route cpu r i = scalar (2^r) i := by
  have pos : 0 < cpu.width := by cases cpu <;> decide
  unfold route
  dsimp only
  split
  · rename_i small
    rw [(packed_exact cpu r _ small (Nat.mod_lt _ (by omega))).2]
    have width : cpu.width ≤ 8 := by cases cpu <;> decide
    have bound : r < 3 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (show 2^r < 2^3 by omega)
    cases cpu <;> interval_cases r <;> simp only [Backend.width,scalar] at * <;>
      first | omega | (congr 1 <;> first | omega | (apply decide_eq_decide.mpr; omega))
  · rw [Nat.div_add_mod' _ _]
    rfl

-- No partial registers are needed by a forward stage. Wide groups
-- fill registers in each half. A final shuffle block fills two registers
-- and consumes width/t successive twiddles.
theorem blocks_fit (cpu : Backend) (log r : ℕ) (large : 4 ≤ log) (before : r < log) :
    (cpu.width ≤ 2^r → cpu.width ∣ 2^r) ∧
    (2^r < cpu.width → 2*cpu.width ∣ 2^log ∧
      2^r ∣ cpu.width ∧ 2^log/(2*cpu.width)*(cpu.width/2^r) = 2^(log-(r+1))) := by
  obtain ⟨k,hk,w⟩ : ∃ k : ℕ, k ≤ 3 ∧ cpu.width = 2^k := by
    cases cpu
    · exact ⟨2,by decide,rfl⟩
    · exact ⟨3,by decide,rfl⟩
  rw [w,← pow_succ']
  constructor
  · exact fun le => pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le)
  · intro small
    have lt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp small
    refine ⟨pow_dvd_pow _ (by omega),pow_dvd_pow _ lt.le,?_⟩
    rw [Nat.pow_div (by omega : k+1 ≤ log) (by decide : 0 < 2),
        Nat.pow_div lt.le (by decide : 0 < 2),← pow_add]
    congr 1
    omega

def cell (cpu : Backend) (r start : ℕ) (twid data : List Word) (i : ℕ) : Word :=
  let addr := route cpu r i
  let a := data[addr.left]?.getD 0
  let b := data[addr.right]?.getD 0
  let w := twid[start+addr.group]?.getD 0
  let pair := butterfly cpu a b w
  ⟨if addr.plus then pair.1 else pair.2, by
    dsimp only [pair]
    rw [butterfly_exact]
    split <;> exact Fin.isLt _⟩

def stage (cpu : Backend) (log r start : ℕ) (twid data : List Word) :=
  (List.range (2^log)).map (cell cpu r start twid data)

theorem stage_exact (cpu : Backend) (log r start : ℕ) (twid data : List Word) :
    stage cpu log r start twid data = NativeGoldNtt.stage log r start twid data := by
  unfold stage NativeGoldNtt.stage
  apply List.map_congr_left
  intro i _
  apply Fin.ext
  simp only [cell,route_exact,scalar,butterfly_exact,decide_eq_true_eq]
  split <;> rfl

def breadth (cpu : Backend) (log : ℕ) (twid : List Word) : ℕ → ℕ → List Word → List Word
  | 0, _, data => data
  | r+1, start, data =>
    breadth cpu log twid r (start*2) (stage cpu log r start twid data)

theorem breadth_exact (cpu : Backend) (log depth half : ℕ) (twid : List Word)
    (r : ℕ) (bound : r ≤ log) (data : List Word) :
    breadth cpu log twid r (2^(log-r)*(2^depth+half)) data =
      NativeGoldNtt.breadth log depth half twid r data := by
  induction r generalizing data with
  | zero => rfl
  | succ r ih =>
    have next : 2^(log-(r+1))*(2^depth+half)*2 = 2^(log-r)*(2^depth+half) := by
      rw [show log-r = log-(r+1)+1 by omega,pow_succ]
      ring
    rw [breadth,next,ih (by omega),stage_exact,NativeGoldNtt.breadth]
    simp only [Nat.mul_add,Nat.mul_comm half]

def depthFirst (cpu : Backend) : (log depth half : ℕ) → List Word → List Word → List Word
  | 0, _, _, _, data => data
  | log+1, depth, half, twid, data =>
    let start := 2^depth + half
    if 2^(log+1) ≤ 1024 then breadth cpu (log+1) twid (log+1) start data
    else
      let next := stage cpu (log+1) log start twid data
      depthFirst cpu log (depth+1) (half*2) twid (next.take (2^log)) ++
        depthFirst cpu log (depth+1) (half*2+1) twid (next.drop (2^log))

theorem depth_exact (cpu : Backend) (log depth half : ℕ) (twid data : List Word) :
    depthFirst cpu log depth half twid data = NativeGoldNtt.depthFirst log depth half twid data := by
  induction log generalizing depth half data with
  | zero => rfl
  | succ log ih =>
    have cutoff : 2^(log+1) ≤ 1024 ↔ log+1 ≤ 10 :=
      Nat.pow_le_pow_iff_right (by decide : 1 < 2) (m := 10) (n := log+1)
    rw [depthFirst,NativeGoldNtt.depthFirst]
    simp only [cutoff]
    split
    · simpa only [Nat.sub_self,pow_zero,one_mul] using
        breadth_exact cpu (log+1) depth half twid (log+1) le_rfl data
    · rw [stage_exact,ih,ih]

end FormalProof4FHE.HasteBoots.NativeGoldSimd
