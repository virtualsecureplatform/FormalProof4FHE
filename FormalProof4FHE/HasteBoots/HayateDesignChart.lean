module
public import FormalProof4FHE.HasteBoots.HayateDesignValuation
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section
/-! A homogeneous affine chart of the cone of maximal minors. The Wronskian coefficients on this chart are algebraically independent. -/
namespace FormalProof4FHE.HasteBoots.HayateDesign
open Finset Module MvPolynomial
open scoped Classical
noncomputable section

variable {F R S : Type} [Field F] [CommRing R] [CommRing S] {K r : ℕ}

abbrev Parameters (K r : ℕ) := Option (Fin r × Fin (K-r))
abbrev Split (K r : ℕ) := (Fin r ⊕ Fin (K-r)) ≃ Fin K

def chart (e : Split K r) (x : Parameters K r → R) (i : Fin r) (j : Fin K) :=
  match e.symm j with
  | .inl k => if i = k then x none else 0
  | .inr k => x (some (i,k))

def pivot (e : Split K r) := fun i => e (Sum.inl i)

theorem chart_map (e : Split K r) (x : Parameters K r → R) (f : R →+* S) :
    (fun i j => f (chart e x i j)) = chart e (fun i => f (x i)) := by
  funext i j
  unfold chart
  cases e.symm j <;> simp [apply_ite f]

theorem chart_pivot (e : Split K r) (x : Parameters K r → R) :
    pivotMatrix (chart e x) (pivot e) = x none • (1 : Matrix (Fin r) (Fin r) R) := by
  apply Matrix.ext
  intro i j
  simp [pivotMatrix,chart,pivot,Matrix.one_apply]

theorem chart_minor (e : Split K r) (x : Parameters K r → R) :
    minor (chart e x) (pivot e) = x none ^ r := by
  change (pivotMatrix _ _).det = _
  rw [chart_pivot,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin]

theorem chart_entry (e : Split K r) (x : Parameters K r → R)
    (i : Fin r) (j : Fin (K-r)) :
    x none ^ r * x (some (i,j)) =
      x none * minor (chart e x) (Function.update (pivot e) i (e (.inr j))) := by
  let A := pivotMatrix (chart e x) (pivot e)
  let b := fun k => chart e x k (e (.inr j))
  have h := congrFun (Matrix.mulVec_cramer A b) i
  have eq : A.updateCol i b =
      pivotMatrix (chart e x) (Function.update (pivot e) i (e (.inr j))) := by
    apply Matrix.ext
    intro k l
    by_cases he : l = i <;> simp [A,b,pivotMatrix,he]
  have sc : A = x none • (1 : Matrix (Fin r) (Fin r) R) := chart_pivot e x
  have d : A.det = x none ^ r := chart_minor e x
  rw [d,show A.mulVec (A.cramer b) = x none • A.cramer b by
    conv => lhs; arg 1; rw [sc]
    rw [Matrix.smul_mulVec, Matrix.one_mulVec],Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,Matrix.cramer_apply,eq] at h
  rw [show b i = x (some (i,j)) by simp [b,chart]] at h
  exact h.symm

def forms (g : F) (e : Split K r) :=
  coordinate (C g) (chart e (X : Parameters K r → MvPolynomial _ F))

theorem forms_independent {g : F} (e : Split K r) (pos : 0 < r)
    (inj : Function.Injective (fun d : Fin K => g ^ d.val)) :
    AlgebraicIndependent F (forms g e) := by
  let P := MvPolynomial (Parameters K r) F
  let x : Parameters K r → P := X
  let A := Algebra.adjoin F (Set.range (forms g e))
  have alg (p) : IsAlgebraic A (minor (chart e x) p) :=
    (integral_minor A inj (chart e x) (fun n => Algebra.subset_adjoin
      (show _ ∈ Set.range (forms g e) from ⟨n,rfl⟩)) p).isAlgebraic
  have ap := alg (pivot e)
  rw [chart_minor] at ap
  have a := IsAlgebraic.of_pow pos ap
  have ax (j) : IsAlgebraic A (x j) := by
    rcases j with _ | ⟨i,j⟩
    · exact a
    apply IsAlgebraic.of_mul (y := x none ^ r) (mem_nonZeroDivisors_of_ne_zero
      (pow_ne_zero _ (X_ne_zero _))) ap
    rw [chart_entry e]
    exact a.mul (alg _)
  have trans : Algebra.IsAlgebraic A P := by
    constructor
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => exact isAlgebraic_algebraMap (⟨C c,A.algebraMap_mem c⟩ : A)
    | add _ _ h1 h2 => exact h1.add h2
    | mul_X _ i h => exact h.mul (ax i)
  apply (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F (forms g e) ?_).1
  simp [Slot,Parameters]

end
end FormalProof4FHE.HasteBoots.HayateDesign
