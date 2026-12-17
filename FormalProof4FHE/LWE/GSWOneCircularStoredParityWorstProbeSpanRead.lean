import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanFiber

/-! # Computing many affine fiber parities on an ordinary stored view -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

noncomputable def fullCost (P : Polynomial ℕ) := size * (testPoly P + 1)

theorem full_build (A : V → Square N) (P : Polynomial ℕ)
    (ha : ∀ i j, Builds S {fun v ↦ A v i j} (P.eval k)) :
    Builds S {fun v ↦ full (A v)} ((fullCost P).eval k) := by
  have hx (i : Fin N) : Builds S {fun v ↦ decide (member (A v) (unitCol i) = true)}
      ((testPoly P).eval k) := by
    simpa using member_build k A (unitCol i) P (by rw [Fintype.card_fin]) ha
  have h := IntervalCover.Circuit.Gates.Validation.every
    (fun i v ↦ member (A v) (unitCol i) = true) hx
  rw [Fintype.card_fin] at h
  simp only [fullCost,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,size_eq]
  convert h using 2
  funext v
  exact decide_eq_decide.mpr Iff.rfl

abbrev Forms (t : ℕ) := V → Fin N → Fin t → Square N

variable {t : ℕ} (A : Forms k t)

noncomputable def readParity : Guess k := fun v j ↦ sweep (fun i ↦ full (A v j i))

noncomputable def parityCost (P T₀ : Polynomial ℕ) :=
  T₀ * (fullCost P + 0 + 1 + 1)

theorem read_build (P T₀ : Polynomial ℕ) (ht : t = T₀.eval k)
    (ha : ∀ j l i o, Builds S {fun v ↦ A v j l i o} (P.eval k)) (j : Fin N) :
    Builds S {fun v ↦ readParity k A v j} ((parityCost P T₀).eval k) := by
  have h := dot_build (fun v i ↦ full (A v j i)) (fun _ _ ↦ true)
    (fun i ↦ full_build k (fun v ↦ A v j i) P (ha j i)) (fun _ ↦ Builds.constant S true)
    Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at h
  simp only [parityCost,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_zero]
  rw [← ht]
  exact h

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
