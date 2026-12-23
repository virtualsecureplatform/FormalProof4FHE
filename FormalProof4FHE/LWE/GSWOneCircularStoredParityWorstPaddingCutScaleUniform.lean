import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutScaleRows

/-! # Uniform mask averaging for noninvertible scaling factors -/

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


local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k


open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)


open Disclosure.Selective.Counts (ticket_embed share share_lower)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (eventually_small scaled)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "BoxVec" => Fin (Fintype.card (Edge k)) → T

open Tangent.Clique.Direct.Flip.Original (size size_eq)

theorem rescale_average (t : ℕ) (F : Coefficients k → ℝ) :
    (𝔼 C, 𝔼 A, F (rescaleMasks k t C A)) = 𝔼 X, F X := by
  let R := fun A : Coefficients k ↦ fun j i ↦ (t:T) * A j i
  have h (C : Coefficients k) :
      (𝔼 A, F (rescaleMasks k t C A)) = 𝔼 A, F (R A + C) := by
    let B : Coefficients k := fun j i ↦ ((C j i).val / t : ℕ)
    refine (Fintype.expect_equiv (Equiv.addRight B) (fun A ↦ F (R A + C))
      (fun A ↦ F (rescaleMasks k t C A)) ?_).symm
    intro A
    apply congrArg F
    funext j i
    have hv : lowOffset k t C j i + (t:T)*B j i = C j i := by
      simp only [lowOffset,B,← Nat.cast_mul,← Nat.cast_add,Nat.mod_add_div,ZMod.natCast_zmod_val]
    change (t:T)*A j i + C j i = (t:T)*(A j i + B j i) + lowOffset k t C j i
    rw [mul_add,add_assoc,add_comm _ (lowOffset k t C j i),hv]
  simp_rw [h]
  rw [Finset.expect_comm]
  have he (A : Coefficients k) : (𝔼 C, F (R A + C)) = 𝔼 X, F X :=
    Fintype.expect_equiv (Equiv.addLeft (R A)) _ F (fun _ ↦ rfl)
  simp only [he,Finset.expect_const Finset.univ_nonempty]

theorem fix_offset (t : ℕ) (F : Coefficients k → ℝ) :
    ∃ C, (𝔼 A, F (rescaleMasks k t C A)) ≤ 𝔼 X, F X := by
  obtain ⟨C,_,hc⟩ := Finset.exists_min_image Finset.univ
    (fun C ↦ 𝔼 A, F (rescaleMasks k t C A)) Finset.univ_nonempty
  exact ⟨C,(Finset.le_expect Finset.univ_nonempty hc).trans (rescale_average k t F).le⟩

def decodesWeight (g : System k → Secret k) (u b : ℕ) (A : Coefficients k) :=
  ∀ (s : Secret k) (e : NoiseT), inBox k b e →
    g (amplitudeRows k Finset.univ A s e u) = s

noncomputable def weightRisk (g : System k → Secret k) (u b : ℕ) :=
  𝔼 A : Coefficients k, if decodesWeight k g u b A then (0:ℝ) else 1

theorem rescale_risk (hk : 1 ≤ k) (t u b r : ℕ) (ht : 0 < t) (hu : t*u = D)
    (hr : t*(b+N) ≤ r) (f : System k → Secret k) :
    ∃ C, weightRisk k (f ∘ rescaleRows k t C) u b ≤ equationRisk k f r := by
  obtain ⟨C,hc⟩ := fix_offset k t (fun A ↦ if decodes k f r A then (0:ℝ) else 1)
  refine ⟨C,le_trans ?_ hc⟩
  apply Finset.expect_le_expect
  intro A _
  by_cases h : decodes k f r (rescaleMasks k t C A)
  · have hd : decodesWeight k (f ∘ rescaleRows k t C) u b A := by
      intro s e he
      rw [Function.comp_apply,rescale_rows k hk t u hu]
      exact h s _ (fun j ↦ (rescale_error_bound k t b ht C s e he j).trans hr)
    rw [ite_eq_left hd,ite_eq_left h]
  rw [ite_eq_right h]
  split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
