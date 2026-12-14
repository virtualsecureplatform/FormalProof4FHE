module
public import FormalProof4FHE.HasteBoots.WhirSharedSumcheck
public import FormalProof4FHE.HasteBoots.WhirCosetFold

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirCosetEvaluation
open ConcreteNTTBitReverse WhirSharedSumcheck
open Finset hiding fold
open WhirBooleanRows (table)
open WhirCosetFold (Block Points even odd layer)
noncomputable section

theorem reverse_bit {b i : ℕ} (width : b+1 ≤ 64) (bound : i < 2^b) (a : Bool) :
    word (b+1) (2*i+a.toNat) = a.toNat * 2^b + word b i := by
  rw [word_eq_narrow _ _ width,word_eq_narrow _ _ (by omega)]
  have eq : BitVec.ofNat (b+1) (2*i+a.toNat) = (BitVec.ofNat b i).concat a := by
    apply BitVec.eq_of_toNat_eq
    have fit : 2*i+a.toNat < 2^(b+1) := by rw [pow_succ]; cases a <;> simp <;> omega
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit,BitVec.toNat_concat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt bound,mul_comm]
  unfold narrow
  rw [eq,BitVec.concat,BitVec.reverse_append,
    show (BitVec.ofBool a).reverse = BitVec.ofBool a by cases a <;> decide]
  change (BitVec.cons a (BitVec.ofNat b i).reverse).toNat = _
  rw [BitVec.toNat_cons',Nat.shiftLeft_eq]

variable {F : Type} [Field F]

def value (d : ℕ) (a : ℕ → F) (x : F) := dot (2^d) a (table x d)

theorem split_value (d : ℕ) (a : ℕ → F) (x : F) :
    value (d+1) a x = value d (fold a x) (x*x) := by
  unfold value dot
  rw [pow_succ',WhirSharedSumcheck.pair]
  apply sum_congr rfl
  intro i hi
  have h0 := fold_table d x 0 i (mem_range.mp hi)
  have h1 := fold_table d x 1 i (mem_range.mp hi)
  simp [fold,eqTerm] at h0 h1
  rw [h0,h1,fold]
  ring

theorem affine (d : ℕ) (a : ℕ → F) (x z : F) :
    value d (fold a x) z = value d (fold a 0) z +
      x * ∑ i ∈ range (2^d), (a (2*i+1)-a (2*i)) * table z d i := by
  unfold value dot
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold fold
  ring

theorem butterfly (two : (2:F) ≠ 0) (d : ℕ) (a : ℕ → F) (x α : F) (nz : x ≠ 0) :
    WhirCosetFold.pair x⁻¹ (value (d+1) a x) (value (d+1) a (-x)) α =
      value d (fold a α) (x*x) := by
  rw [WhirCosetFold.pair,split_value,split_value,neg_mul_neg,
    affine d a x,affine d a (-x),affine d a α]
  field_simp
  ring


variable {b k : ℕ}

def index (block : Fin (2^b)) {r : ℕ} (j : Fin (2^r)) := block.val * 2^r + j.val

theorem index_lt (block : Fin (2^b)) {r : ℕ} (j : Fin (2^r)) :
    index block j < 2^(b+r) := by
  rw [pow_add]
  exact (show index block j < (block.val+1)*2^r by
    unfold index
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left j.isLt _).trans_le (Nat.mul_le_mul_right _ block.isLt)

def gen (w : F) (k r : ℕ) := w^(2^(k-r))

def point (w : F) (k : ℕ) (block : Fin (2^b)) {r : ℕ} (j : Fin (2^r)) :=
  gen w k r ^ word (b+r) (index block j)

def inverses (w : F) (k : ℕ) (block : Fin (2^b)) : Points F := fun r j =>
  let len := 2^(b+(r+1))
  gen w k (r+1) ^ ((len - word (b+(r+1)) (index block (even j))) % len)

theorem opp {w : F} {r : ℕ} (step : r < k) (half : w^(2^(b+k-1)) = -1) :
    gen w k (r+1) ^ (2^(b+r)) = -1 := by
  rw [gen,← pow_mul,← pow_add,show k-(r+1)+(b+r) = b+k-1 by omega,half]

theorem reciprocal {x : F} {n e : ℕ} (root : x^n = 1) (lt : e < n) :
    x^((n-e)%n) = (x^e)⁻¹ := by
  by_cases h : e = 0
  · simp [h]
  rw [Nat.mod_eq_of_lt (by omega)]
  exact eq_inv_of_mul_eq_one_left (by rw [← pow_add,Nat.sub_add_cancel lt.le,root])

theorem siblings {w : F} {r : ℕ} (step : r < k) (width : b+k ≤ 64)
    (half : w^(2^(b+k-1)) = -1) (block : Fin (2^b)) (j : Fin (2^r)) :
    let x := point w k block (even j)
    x ≠ 0 ∧ point w k block (odd j) = -x ∧ x*x = point w k block j ∧
      inverses w k block r j = x⁻¹ := by
  intro x
  have hw : b+r+1 ≤ 64 := by omega
  have l : word (b+(r+1)) (index block (even j)) = word (b+r) (index block j) := by
    have idx : index block (even j) = 2 * index block j := by
      simp only [index,even,pow_succ]; ring
    rw [← Nat.add_assoc,idx]
    simpa using reverse_bit hw (index_lt block j) false
  have h : word (b+(r+1)) (index block (odd j)) = 2^(b+r) + word (b+r) (index block j) := by
    have idx : index block (odd j) = 2 * index block j + 1 := by
      simp only [index,odd,pow_succ]; ring
    rw [← Nat.add_assoc,idx]
    simpa using reverse_bit hw (index_lt block j) true
  have neg := opp step half
  have root : gen w k (r+1) ^ (2^(b+(r+1))) = 1 := by
    rw [← Nat.add_assoc,pow_succ (2:ℕ) (b+r),pow_mul,neg]; ring
  have nz : gen w k (r+1) ≠ 0 := by
    intro e
    rw [e,zero_pow (by positivity)] at root
    exact zero_ne_one root
  dsimp only [x,point,inverses]
  refine ⟨pow_ne_zero _ nz,?_,?_,reciprocal root (word_lt _ _ (by omega))⟩
  · rw [l,h,pow_add,neg,neg_one_mul]
  · have square : gen w k (r+1) ^ 2 = gen w k r := by
      rw [gen,← pow_mul,← pow_succ,show k-(r+1)+1 = k-r by omega]; rfl
    rw [l,← sq,pow_right_comm,square]

def code (w : F) (k : ℕ) (block : Fin (2^b)) (d r : ℕ) (a : ℕ → F) : Block F r :=
  fun j => value (d+r) a (point w k block j)

theorem layer_code (two : (2:F) ≠ 0) {w : F} {r : ℕ} (step : r < k) (width : b+k ≤ 64)
    (half : w^(2^(b+k-1)) = -1) (block : Fin (2^b)) (d : ℕ) (a : ℕ → F) (α : F) :
    layer (inverses w k block r) (code w k block d (r+1) a) α =
      code w k block d r (fold a α) := by
  funext j
  obtain ⟨nz,neg,square,inv⟩ := siblings step width half block j
  simp only [layer,code,← Nat.add_assoc,neg,inv]
  rw [butterfly two _ _ _ _ nz,square]

theorem all_layers (two : (2:F) ≠ 0) {w : F} (width : b+k ≤ 64)
    (half : w^(2^(b+k-1)) = -1) (block : Fin (2^b)) (d : ℕ)
    (r : ℕ) (le : r ≤ k) (a : ℕ → F) (α : Fin r → F) :
    WhirCosetFold.fold (inverses w k block) r (code w k block d r a) α =
      value d (folds (List.ofFn α) a) (point w k block (r := 0) 0) := by
  induction r generalizing a with
  | zero => simp [WhirCosetFold.fold,code,folds]
  | succ r ih =>
    rw [WhirCosetFold.fold,layer_code two le width half,ih (by omega),List.ofFn_succ,folds]
    rfl

def addr (block : Fin (2^b)) (j : Fin (2^k)) : Fin (2^(b+k)) := ⟨_,index_lt block j⟩

def domain (w : F) (n : ℕ) (i : Fin (2^n)) := w ^ word n i.val

/-- The actual contiguous block in bit-reversed order. The output point
uses the generator raised to the block size. -/
theorem exact_fold (two : (2:F) ≠ 0) {w : F} (width : b+k ≤ 64)
    (half : w^(2^(b+k-1)) = -1) (block : Fin (2^b)) (d : ℕ)
    (a : ℕ → F) (α : Fin k → F) :
    WhirCosetFold.fold (inverses w k block) k
      (fun j => value (d+k) a (domain w (b+k) (addr block j))) α =
      value d (folds (List.ofFn α) a) (domain (w^(2^k)) b block) := by
  have h := all_layers two width half block d k le_rfl a α
  unfold code at h
  simpa [point,gen,index,domain,addr] using h

open WhirBooleanRows (encode decode decode_encode)
open WhirAuxLinear (combine trap)
open scoped Classical

def coeffs (d : ℕ) (a : ℕ → F) : Fin (2^d) → F := fun i => encode d a i.val

theorem power_sum (d : ℕ) (a : ℕ → F) (z : F) :
    value d a z = combine (coeffs d a) z := by
  have h := WhirBooleanRows.power d z (encode d a)
  unfold WhirBooleanRows.dot at h
  rw [value,dot,combine]
  refine Eq.trans ?_ (h.trans ?_)
  · apply sum_congr rfl
    intro i hi
    rw [decode_encode d a i (mem_range.mp hi)]
  · rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    exact mul_comm _ _

theorem coeffs_inj (d : ℕ) (a e : ℕ → F) (h : coeffs d a = coeffs d e) :
    ∀ i < 2^d, a i = e i := by
  intro i hi
  rw [← decode_encode d a i hi,← decode_encode d e i hi]
  exact WhirBooleanRows.decode_congr d (fun j hj => congrFun h ⟨j,hj⟩) i hi

theorem roots [Fintype F] (n : ℕ) (c : Fin n → F) (pos : 0 < n) :
    (univ.filter (trap c)).card ≤ n-1 := by
  cases n with
  | zero => omega
  | succ n => exact WhirAuxLinear.count _

def collisions (d : ℕ) (a e : ℕ → F) (xs : Fin (2^b) → F) :=
  univ.filter fun i => trap (coeffs d a - coeffs d e) (xs i)

theorem count [Fintype F] (d : ℕ) (a e : ℕ → F) {xs : Fin (2^b) → F}
    (inj : Function.Injective xs) : (collisions d a e xs).card ≤ 2^d-1 := by
  rw [← card_image_of_injective _ inj]
  refine (card_le_card ?_).trans (roots _ (coeffs d a - coeffs d e) (by positivity))
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩

theorem collision (d : ℕ) (a e : ℕ → F) (xs : Fin (2^b) → F)
    (ne : ¬ ∀ i < 2^d, a i = e i) (j : Fin (2^b))
    (same : value d a (xs j) = value d e (xs j)) : j ∈ collisions d a e xs := by
  rw [power_sum,power_sum] at same
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · rw [difference,sub_eq_zero]; exact same
  · by_contra! eq
    exact ne (coeffs_inj _ _ _ (sub_eq_zero.mp (funext eq)))


theorem injective {w : F} (two : (2:F) ≠ 0) (width : b+k ≤ 64)
    (pos : 0 < b+k) (half : w^(2^(b+k-1)) = -1) :
    Function.Injective (domain (w^(2^k)) b) := by
  have odd : (-1:F) ≠ 1 := by
    intro h
    apply two
    linear_combination -h
  have root := NTTRootCheck.primitive_of_half_power _ w odd half
  rw [Nat.sub_add_cancel pos] at root
  have shrunk : IsPrimitiveRoot (w^(2^k)) (2^b) :=
    root.pow (by positivity) (by rw [← Nat.pow_add,Nat.add_comm k])
  intro i j h
  exact Fin.ext (word_injective _ _ _ (by omega) i.isLt j.isLt
    (shrunk.pow_inj (word_lt _ _ (by omega)) (word_lt _ _ (by omega)) h))

open WhirSharedShake WhirJointQueries WhirMachinePrefixes InputIndexedOracle MeasureTheory

/-- Only indices outside the fixed exceptional blocks have to open
the prescribed encoding. No global codeword promise is required. -/
def Test (w : F) (d : ℕ) (a target : ℕ → F) (α : Fin k → F)
    (noise : Finset (Fin (2^b))) (j : Fin (2^b)) :=
  ∃ v : Block F k,
    (j ∉ noise → ∀ i, v i = value (d+k) a (domain w (b+k) (addr j i))) ∧
    WhirCosetFold.fold (inverses w k j) k v α =
      value d target (domain (w^(2^k)) b j)

theorem allowed {w : F} (two : (2:F) ≠ 0) (width : b+k ≤ 64)
    (half : w^(2^(b+k-1)) = -1) (d : ℕ) (a target : ℕ → F) (α : Fin k → F)
    (ne : ¬ ∀ i < 2^d, target i = folds (List.ofFn α) a i)
    (noise : Finset (Fin (2^b))) (j : Fin (2^b)) (ok : Test w d a target α noise j) :
    j ∈ noise ∪ collisions d target (folds (List.ofFn α) a) (domain (w^(2^k)) b) := by
  by_cases h : j ∈ noise
  · exact mem_union_left _ h
  obtain ⟨v,hv,eq⟩ := ok
  rw [funext (hv h),exact_fold two width half] at eq
  exact mem_union_right _ (collision _ _ _ _ ne j eq.symm)

variable {S : Type} (step : S → OracleMachine.Command S Bool)
    (start : S) (seed : Seed) (q t cut : ℕ) (out : Log (S ⊕ Bool) → Nonce)

def queryCost (q cut t b d errors : ℕ) :=
  ((q+1 : ℕ) : ENNReal) * ENNReal.ofReal (budget cut t b (errors + (2^d-1)) : ℝ)

/-- The nonce can be chosen after adaptive observations. Rows, folds and
error sets here are fixed for the seed before the nonce search. -/
theorem query [Fintype F] {w : F} (two : (2:F) ≠ 0) (width : b+k ≤ 64)
    (pos : 0 < b+k) (half : w^(2^(b+k-1)) = -1) (length : seed.1.length = 32)
    (d : ℕ) (a target : ℕ → F) (α : Fin k → F) (noise : Finset (Fin (2^b))) :
    ∃ exc : Set World, law exc ≤ queryCost q cut t b d noise.card ∧
    ∀ u ∉ exc, let nonce := out (past step start q u).run
      powPass cut (block u (powInput seed nonce) 0 64) →
      (∀ j ∈ (positions seed nonce b t u).mergeSort.dedup,
        ∃ i : Fin (2^b), i.val = j ∧ Test w d a target α noise i) →
      ∀ i < 2^d, target i = folds (List.ofFn α) a i := by
  let bad := noise ∪ collisions d target (folds (List.ofFn α) a) (domain (w^(2^k)) b)
  have cap : bad.card ≤ noise.card + (2^d-1) :=
    (card_union_le _ _).trans (Nat.add_le_add_left (count _ _ _ (injective two width pos half)) _)
  have bound := WhirNonceSearch.search step seed t (WhirSharedShake.shared seed t length)
    start q cut (bits := b) (by omega) out (fun _ => bad) _ (fun _ => cap)
  refine ⟨_,bound,?_⟩
  intro u outside nonce hp tests
  by_contra ne
  apply outside
  rw [← digest_same seed length] at hp
  have all : ∀ j ∈ (positions seed nonce b t u).mergeSort.dedup, j ∈ bad.image Fin.val := by
    intro j hj
    obtain ⟨i,hi,ok⟩ := tests j hj
    exact mem_image.mpr ⟨i,allowed two width half d a target α ne noise i ok,hi⟩
  rw [unique_iff,← positions_same seed _ _ _ u,positions_eq] at all
  refine ⟨hp,?_⟩
  intro i
  have mem := all _ (List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩)
  obtain ⟨j,hj,he⟩ := mem_image.mp mem
  exact (Fin.ext he : j = _) ▸ hj


open WhirGoldFour (K)
open WhirPriorScalars NativeTranscript
open NativeRootMessage (Digest)

variable {r : ℕ} {profile : Digest} {plan : Fin r → Request}
    {state : Input → View r → State K} {msg : Input → Fin 3 → K}
    {u : World} {log : List Observation} {pre last : Input} {s endState : State K}

theorem traced {xs : List K} (run : Trace profile plan state msg u log xs pre s last endState) :
    endState.row = folds xs s.row ∧ endState.size * 2^xs.length = s.size := by
  induction xs generalizing pre s with
  | nil =>
    rw [Trace] at run
    simp [run.2,folds]
  | cons x xs ih =>
    rw [Trace] at run
    obtain ⟨bytes,post,v,_,_,even,_,_,rest⟩ := run
    obtain ⟨eq,sz⟩ := ih rest
    refine ⟨eq,?_⟩
    rw [List.length_cons,pow_succ,← mul_assoc,sz,Nat.mul_comm]
    exact even

theorem trace_size {α : Fin k → K} (d : ℕ)
    (run : Trace profile plan state msg u log (List.ofFn α) pre s last endState)
    (sz : s.size = 2^(d+k)) : endState.size = 2^d := by
  have h := (traced run).2
  rw [List.length_ofFn,sz,pow_add] at h
  exact Nat.eq_of_mul_eq_mul_right (by positivity) h

/-- A sampled block contributes its folded value to a specific shift
entry. No equation for the new row is assumed in this test. -/
def ShiftTest (w : K) (a : ℕ → K) (c : Shift) (α : Fin k → K)
    (noise : Finset (Fin (2^b))) (j : Fin (2^b)) :=
  ∃ (i : Fin c.count) (v : Block K k),
    c.point i = domain (w^(2^k)) b j ∧
    (j ∉ noise → ∀ l, v l = value (c.vars+k) a (domain w (b+k) (addr j l))) ∧
    WhirCosetFold.fold (inverses w k j) k v α = c.value i

theorem shift_test {w : K} {a : ℕ → K} {c : Shift} {α : Fin k → K}
    {noise : Finset (Fin (2^b))} {j : Fin (2^b)}
    (size : c.base.size = 2^c.vars) (points : c.Points) (h : ShiftTest w a c α noise j) :
    Test w c.vars a c.base.row α noise j := by
  obtain ⟨i,v,pt,auth,eq⟩ := h
  refine ⟨v,auth,?_⟩
  rw [eq,← points i,size,Shift.weights,pt]
  rfl

theorem bridge {w : K} (two : (2:K) ≠ 0) (width : b+k ≤ 64)
    (pos : 0 < b+k) (half : w^(2^(b+k-1)) = -1) (length : seed.1.length = 32)
    (d : ℕ) (a target : ℕ → K) (α : Fin k → K) (noise : Finset (Fin (2^b))) :
    ∃ exc : Set World, law exc ≤ queryCost q cut t b d noise.card ∧
    ∀ u ∉ exc, let nonce := out (past step start q u).run
      powPass cut (block u (powInput seed nonce) 0 64) →
      ∀ c : Shift, c.vars = d → c.base.row = target →
      (∀ j ∈ (positions seed nonce b t u).mergeSort.dedup,
        ∃ i : Fin (2^b), i.val = j ∧ ShiftTest w a c α noise i) →
      ∀ (pre last : Input) (s endState : State K) (log : List Observation),
      Trace profile plan state msg u log (List.ofFn α) pre s last endState →
      s.row = a → s.size = 2^(c.vars+k) → c.base.size = 2^c.vars →
      c.base.sigma = endState.sigma →
      (∀ i < endState.size, c.base.weight i = endState.weight i) → Bridge endState c := by
  obtain ⟨exc,sz,good⟩ := query step start seed q t cut out two width pos half length
    d a target α noise
  refine ⟨exc,sz,?_⟩
  intro u outside nonce hp c vars tgt tests pre last s e log run row size base sigma weights
  have dim := trace_size c.vars run size
  refine ⟨base,base.trans dim.symm,sigma,weights,?_⟩
  intro points
  rw [dim,(traced run).1,row]
  subst d target
  apply good u outside hp
  intro j hj
  obtain ⟨i,hi,h⟩ := tests j hj
  exact ⟨i,hi,shift_test base points h⟩

theorem terminal {w : K} (two : (2:K) ≠ 0) (width : b+k ≤ 64)
    (pos : 0 < b+k) (half : w^(2^(b+k-1)) = -1) (length : seed.1.length = 32)
    (d : ℕ) (a f : ℕ → K) (α : Fin k → K) (noise : Finset (Fin (2^b))) :
    ∃ exc : Set World, law exc ≤ queryCost q cut t b d noise.card ∧
    ∀ u ∉ exc, let nonce := out (past step start q u).run
      powPass cut (block u (powInput seed nonce) 0 64) →
      (∀ j ∈ (positions seed nonce b t u).mergeSort.dedup,
        ∃ i : Fin (2^b), i.val = j ∧ Test w d a f α noise i) →
      ∀ (pre last : Input) (s endState : State K) (log : List Observation),
      Trace profile plan state msg u log (List.ofFn α) pre s last endState →
      s.row = a → s.size = 2^(d+k) →
      dot endState.size f endState.weight = endState.sigma → Final f endState := by
  obtain ⟨exc,sz,good⟩ := query step start seed q t cut out two width pos half length d a f α noise
  refine ⟨exc,sz,?_⟩
  intro u outside nonce hp tests pre last s e log run row size eq
  refine ⟨?_,eq⟩
  rw [trace_size d run size,(traced run).1,row]
  exact good u outside hp tests

/-- Loop in eval_multilinear_at_pow. -/
def powEval : ℕ → (ℕ → F) → F → F
  | 0, a, _ => a 0
  | n+1, a, x => powEval n (fold a x) (x*x)

theorem pow_eval (d : ℕ) (a : ℕ → F) (x : F) : powEval d a x = value d a x := by
  induction d generalizing a x with
  | zero => simp [powEval,value,dot,table]
  | succ d ih => rw [powEval,split_value,ih]

variable {m : ℕ}

/-- Combine openings after coset folding, including the mask at index m. -/
theorem pair_mix (a e : Fin m → F) (x α eta : F) :
    WhirCosetFold.pair x (combine a eta) (combine e eta) α =
      combine (fun i => WhirCosetFold.pair x (a i) (e i) α) eta := by
  simp only [WhirCosetFold.pair,combine,← sum_add_distrib,← sum_sub_distrib,sum_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem fold_mix (xs : Points F) (k : ℕ) (v : Fin m → Block F k) (α : Fin k → F) (eta : F) :
    WhirCosetFold.fold xs k (fun j => combine (fun i => v i j) eta) α =
      combine (fun i => WhirCosetFold.fold xs k (v i) α) eta := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [WhirCosetFold.fold]
    unfold layer
    simp only [pair_mix]
    exact ih (fun i => layer (xs k) (v i) (α 0)) (Fin.tail α)

theorem value_mix (d : ℕ) (a : Fin m → ℕ → F) (x eta : F) :
    value d (fun j => combine (fun i => a i j) eta) x =
      combine (fun i => value d (a i) x) eta := by
  simp only [value,dot,combine,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

theorem batch_test {w : F} (d : ℕ) (a : Fin m → ℕ → F) (target : ℕ → F)
    (α : Fin k → F) (noise : Finset (Fin (2^b))) (j : Fin (2^b)) (eta : F)
    (v : Fin m → Block F k)
    (auth : j ∉ noise → ∀ i l, v i l = value (d+k) (a i) (domain w (b+k) (addr j l)))
    (eq : combine (fun i => WhirCosetFold.fold (inverses w k j) k (v i) α) eta =
      powEval d target (domain (w^(2^k)) b j)) :
    Test w d (fun l => combine (fun i => a i l) eta) target α noise j := by
  refine ⟨fun l => combine (fun i => v i l) eta,?_,?_⟩
  · intro clean l
    rw [value_mix]
    exact congrArg (fun f => combine f eta) (funext fun i => auth clean i l)
  · rw [fold_mix,eq,pow_eval]


theorem batch_shift {w : K} (a : Fin m → ℕ → K) (c : Shift)
    (α : Fin k → K) (noise : Finset (Fin (2^b))) (j : Fin (2^b)) (eta : K)
    (v : Fin m → Block K k) (h : Fin c.count)
    (pt : c.point h = domain (w^(2^k)) b j)
    (auth : j ∉ noise → ∀ i l, v i l = value (c.vars+k) (a i) (domain w (b+k) (addr j l)))
    (eq : combine (fun i => WhirCosetFold.fold (inverses w k j) k (v i) α) eta = c.value h) :
    ShiftTest w (fun l => combine (fun i => a i l) eta) c α noise j := by
  refine ⟨h,fun l => combine (fun i => v i l) eta,pt,?_,?_⟩
  · intro clean l
    rw [value_mix]
    exact congrArg (fun f => combine f eta) (funext fun i => auth clean i l)
  · rw [fold_mix,eq]

open WhirParameters (round7Aux4M15C128Schedule)
open WhirClassicalRounds (draws factor indexBits)

def scheduled (i : Fin 4) (errors : ℕ) : ℚ :=
  let s := round7Aux4M15C128Schedule
  let b := indexBits s i.val
  let d := s.roundVars i.val - factor s i.val
  budget (2^(24-17)) (draws s i.val) b (errors + (2^d-1))

theorem scheduled_max (i : Fin 4) :
    scheduled i (2^(indexBits round7Aux4M15C128Schedule i.val) / 64) ≤ 1 / 2^200 := by
  fin_cases i <;> decide +kernel


theorem scheduled_bound (i : Fin 4) (errors : ℕ)
    (le : errors ≤ 2^(indexBits round7Aux4M15C128Schedule i.val) / 64)
    (grind : cut ≤ 2^(24-17)) :
    let s := round7Aux4M15C128Schedule
    queryCost q cut (draws s i.val) (indexBits s i.val)
      (s.roundVars i.val - factor s i.val) errors ≤
      ((q+1 : ℕ) : ENNReal) * ENNReal.ofReal ((1 / 2^200 : ℚ) : ℝ) := by
  intro s
  apply mul_le_mul_of_nonneg_left _ bot_le
  apply WhirRomSecurity.ofReal_rat_le_of_le
  refine le_trans ?_ (scheduled_max i)
  unfold scheduled budget
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr grind) (by positivity)
  · exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.add_le_add_right le _)) (by positivity)) _

end
end FormalProof4FHE.HasteBoots.WhirCosetEvaluation
