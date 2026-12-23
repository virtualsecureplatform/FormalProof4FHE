module

public import FormalProof4FHE.TFHE.PBSLookup

@[expose] public section

/-!
# Numerical errors in key generation and in CMUX

A rounded negacyclic mask-secret product changes only the body of a
TRLWE encryption of zero. A later external product weights each such
error by one signed gadget digit. The numerical error of the external
product itself affects both output components.
-/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words

noncomputable section

variable {p : Params} {k c u bits : ℕ}

abbrev BodyError (p : Params) := Bool → Fin p.levels → Index → ℤ

def bodies (e : BodyError p) : KeyBlock p :=
  fun b r body j => if body then e b r j else 0

def contribution (d : Digits p.levels) (e : BodyError p) : Stored :=
  fun b j => product d (fun a r => extend (bodies e a r)) b j.val

theorem extend_add (x y : Stored) : extend (x+y) = extend x + extend y := by
  funext b j
  simp only [extend, Pi.add_apply, mul_add]

theorem contribution_eq (d : Digits p.levels) (e : BodyError p) :
    extend (contribution d e) = product d (fun a r => extend (bodies e a r)) := by
  funext b j
  have h := compatible_product d (bodies e) b j 0
  rw [sub_zero, sub_zero] at h
  exact h.symm

theorem contribution_le (e : BodyError p) (h : ∀ b r j, |(e b r j : ℝ)| ≤ k)
    (key : Index → ℤ) (diff : Stored) (j : ℤ) :
    |(projection key (extend (contribution (decompose p.bgBits p.levels diff) e)) j : ℝ)| ≤
      2 * (p.levels:ℝ) * 1024 * maxDigit p * k := by
  let d := decompose p.bgBits p.levels diff
  have ht (b : Bool) (r : Fin p.levels) (i : Index) :
      |(d b r i : ℝ) * (extend (bodies e b r) true (j-i.val):ℝ)| ≤ (maxDigit p:ℝ) * k := by
    have hs : |(sign (j-i.val):ℝ)| = 1 := by exact_mod_cast abs_sign _
    rw [abs_mul, extend, Int.cast_mul, abs_mul, hs, one_mul]
    exact mul_le_mul (signedDigit_le _ _ _ _) (h _ _ _) (abs_nonneg _) (by positivity)
  have hz (i : ℤ) : product d (fun a r => extend (bodies e a r)) false i = 0 := by
    simp [product, bodies, extend]
  rw [contribution_eq, projection]
  unfold d at hz
  simp_rw [hz, mul_zero, Finset.sum_const_zero, sub_zero]
  simp only [product, Int.cast_sum, Int.cast_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _b : Bool, ∑ _r : Fin p.levels, ∑ _i : Index, (maxDigit p:ℝ) * k := by
      refine Finset.sum_le_sum fun b _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun r _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum fun i _ => ht b r i
    _ = _ := by simp [Index]; ring

/-- Separate component bounds in high torus units. The key-generation
error may depend on all the current key rows. The CMUX error uses those
perturbed rows. They need no centering or probabilistic assumptions. -/
structure Numerical (p : Params) (k c : ℕ) where
  gen : Fin p.n → KeyBlock p → BodyError p
  cmux : Backend p
  key_bound : ∀ i rows b r j, |(gen i rows b r j:ℝ)| ≤ k
  cmux_bound : ∀ i a old rows b j, |(cmux i a old rows b j:ℝ)| ≤ c

namespace Numerical

variable (n : Numerical p k c)

def generated (i : Fin p.n) (rows : KeyBlock p) : KeyBlock p :=
  rows + bodies (n.gen i rows)

def backend : Backend p := fun i a old rows =>
  contribution (decompose p.bgBits p.levels (difference a i old)) (n.gen i rows) +
    n.cmux i a old (n.generated i rows)

theorem step (a : AddressData p) (i : Fin p.n) (old : Stored) (rows : KeyBlock p) :
    cmuxStep n.backend a i old rows = cmuxStep n.cmux a i old (n.generated i rows) := by
  have he : (fun b r => extend (n.generated i rows b r)) =
      (fun b r => extend (rows b r)) + (fun b r => extend (bodies (n.gen i rows) b r)) := by
    funext b r
    exact extend_add _ _
  rw [cmuxStep, cmuxStep, backend, extend_add, contribution_eq, he, update, update]
  simp only [product_add]
  congr 1
  abel

theorem bounded (s : Setup p) (h : componentBudget p k c ≤ u) : Bounded s n.backend u := by
  intro i a old rows j
  have hc := backend_le s.highKey s.highSmall _ j _ (n.cmux_bound i a old (n.generated i rows))
  rw [backend, extend_add, project_add, Int.cast_add]
  refine ((abs_add_le _ _).trans (add_le_add
    (contribution_le _ (n.key_bound i rows) _ _ _) hc)).trans ?_
  unfold componentBudget at h
  exact_mod_cast h

/-- Actual block order with the key errors already present when calling CMUX. -/
def accumulator (s : Setup p) (center : ℤ) (x : Errors p) (lut : LUT) : Stored :=
  let a := s.address center x
  states (firstAcc lut a)
    (fun i old => cmuxStep n.cmux a i old (n.generated i (s.block x i))) p.n

theorem accumulator_eq (s : Setup p) (center : ℤ) (x : Errors p) (lut : LUT) :
    n.accumulator s center x lut = s.acc n.backend center x lut p.n := by
  simp only [accumulator, Setup.acc, n.step]

def execute (s : Setup p) (center : ℤ) (x : Errors p) (lut : LUT) : Bool :=
  decodeWord (extracted s.highKey (n.accumulator s center x lut))

theorem execute_eq (s : Setup p) (center : ℤ) (x : Errors p) (lut : LUT) :
    n.execute s center x lut = s.evaluate n.backend center x lut := by
  rw [execute, n.accumulator_eq, Setup.evaluate]

theorem withInput (ok : check p bits u = true) (v : InputLaw p)
    (s : Setup p) (h : componentBudget p k c ≤ u)
    {lut : LUT} {center : ℤ} {bit : Bool} (hw : Window lut center bit)
    (rows : RowLaws p := .normal p) :
    (samplingLaw p v.measure rows).real {x | n.execute s center (words x) lut ≠ bit} ≤ 1 / 2^bits := by
  simp only [n.execute_eq]
  exact inputLookup ok v s n.backend (n.bounded s h) hw rows

theorem lookup (ok : check p bits u = true) (hf : p.inputMSE = p.bkSD^2)
    (s : Setup p) (h : componentBudget p k c ≤ u)
    {lut : LUT} {center : ℤ} {bit : Bool} (hw : Window lut center bit) :
    (idealLaw p).real {x | n.execute s center (words x) lut ≠ bit} ≤ 1 / 2^bits :=
  n.withInput ok (.fresh p hf) s h hw

theorem withMeans {caps : MeanCaps} (ok : checkMeans p bits u caps = true)
    (hp : valid p = true) (v : InputLaw p) (s : Setup p) (h : componentBudget p k c ≤ u)
    {lut : LUT} {center : ℤ} {bit : Bool} (hw : Window lut center bit)
    (l : Forecasts s n.backend center lut v hp (n.bounded s h) caps) :
    (lawWith p v.measure).real {x | n.execute s center (words x) lut ≠ bit} ≤ 1 / 2^bits := by
  simp only [n.execute_eq]
  exact inputMeanLookup ok hp v s n.backend (n.bounded s h) hw l

theorem refresh (ok : check p bits u = true) (hf : p.inputMSE = p.bkSD^2)
    (s : Setup p) (h : componentBudget p k c ≤ u) (bit : Bool) :
    (idealLaw p).real {x | n.execute s (encodeWord bit) (words x) positive ≠ bit} ≤ 1 / 2^bits := by
  simp only [n.execute_eq]
  exact soundIdeal ok hf s n.backend (n.bounded s h) bit

end Numerical
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Words
