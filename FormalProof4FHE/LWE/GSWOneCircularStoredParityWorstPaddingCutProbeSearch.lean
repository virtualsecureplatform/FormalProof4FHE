import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutProbeDensity

/-! # From sound membership to search at fixed secret and on whole fibers -/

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



variable (b l : ℕ) (F : System k → Bool)

theorem fixed_probe_bound (hk : 3 ≤ k)
    (hb : (4*(2*b)+2)*2 ≤ radixSize k) (hl : l < radixSize k) (hf : soundTest k F b)
    (s : Secret k) (e : NoiseT) (he : ∀ j, (LatticeCrypto.centeredRepr (e j)).natAbs ≤ b) :
    (𝔼 A, if probeDecoder k F l (equations k A s e) = s then (0:ℝ) else 1) ≤
      (𝔼 A, if F (equations k A s e) = true then (0:ℝ) else 1) +
        1/(2:ℝ)^N + (N:ℝ)/((l:ℝ)+1) := by
  have h := column_density k hk b l hb (fun A ↦ F (equations k A s e) = true)
    (fun A ↦ probeDecoder k F l (equations k A s e) = s)
    (fun A ha _ hp ↦ probe_decode k hk b l (by omega) hl F hf A ha s e he (fun i _ ↦ hp i))
  exact h

theorem mask_probe_bound (hk : 3 ≤ k)
    (hb : (4*(2*b)+2)*2 ≤ radixSize k) (hl : l < radixSize k) (hf : soundTest k F b) :
    equationRisk k (probeDecoder k F l) b ≤ maskLoss k F b +
      1/(2:ℝ)^N + (N:ℝ)/((l:ℝ)+1) := by
  apply column_density k hk b l hb (exactAtMask k F b) (decodes k (probeDecoder k F l) b)
  intro A ha _ hp s e he
  apply probe_decode k hk b l (by omega) hl F hf A ha s e he
  intro i _
  obtain ⟨a,hx⟩ := hp i
  refine ⟨a,?_⟩
  rw [hx _ (fun _ ↦ rfl)]
  apply decide_eq_true
  exact ⟨s,fun j ↦ by simpa only [equations,residual,add_sub_cancel_left] using he j⟩

theorem single_to_joint (hk : 3 ≤ k)
    (hb : (4*(2*b)+2)*2 ≤ radixSize k) (hl : l < radixSize k) (hf : soundTest k F b) :
    jointMaskLoss k (accepts k (probeDecoder k F l)) b ≤ maskLoss k F b +
      1/(2:ℝ)^N + (N:ℝ)/((l:ℝ)+1) :=
  (joint_mask_bound k _ _).trans (mask_probe_bound k b l F hk hb hl hf)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
