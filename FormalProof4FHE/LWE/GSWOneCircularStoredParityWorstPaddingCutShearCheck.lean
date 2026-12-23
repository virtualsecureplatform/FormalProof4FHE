import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutShearGuess

/-! # Verifying every proposed secret on the unshifted input -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}



open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)



variable (g : System k → Secret k) (b d : ℕ) (z : Fin n → ShearSeed k m)

def shearCandidate (p : Fin n × Fin (N*m+1)) : System k → Secret k :=
  g ∘ addRows k (shearOffset k d (z p.1) p.2)

noncomputable def shearCheck (X : System k) :=
  decide (∃ p, accepts k (shearCandidate k g d z p) b X = true)

theorem shear_sound : soundTest k (shearCheck k g b d z) b := by
  intro X hx
  obtain ⟨p,hp⟩ := of_decide_eq_true hx
  exact accepts_sound k (shearCandidate k g d z p) b X hp

theorem shear_exact (A : Coefficients k)
    (h : ∃ i, shiftedSuccess k g (b + N*2^d) d (z i) A) :
    exactAtMask k (shearCheck k g b d z) b A := by
  intro X hx
  apply Bool.eq_iff_iff.mpr
  constructor
  · exact fun he ↦ decide_eq_true (shear_sound k g b d z X he)
  intro he
  obtain ⟨s,hs⟩ := exhaustive_sound k b X he
  obtain ⟨i,hi'⟩ := h
  let e := fun j ↦ residual k s (productBit k s j) (X j)
  have hr : equations k A s e = X := by
    funext j
    apply Prod.ext
    · exact (hx j).symm
    simp only [equations,e,residual,hx,add_sub_cancel]
  let p := (i,shearGuess k s (z i).2.1)
  have hg : shearCandidate k g d z p X = s := by
    rw [← hr]
    simp only [shearCandidate,p,Function.comp_apply,shear_equation]
    exact hi' s _ (shear_error_le k d _ s e b hs)
  refine decide_eq_true ⟨p,?_⟩
  exact decide_eq_true (show consistent k (shearCandidate k g d z p X) X b by rw [hg]; exact hs)

theorem shear_miss :
    maskLoss k (shearCheck k g b d z) b ≤ listMiss (shiftedSuccess k g (b + N*2^d) d) z := by
  apply Finset.expect_le_expect
  intro A _
  by_cases h : ∃ i, shiftedSuccess k g (b + N*2^d) d (z i) A
  · rw [ite_eq_left (shear_exact k g b d z A h)]
    unfold flag
    split <;> norm_num
  push Not at h
  simp only [flag,ite_eq_left h]
  split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
