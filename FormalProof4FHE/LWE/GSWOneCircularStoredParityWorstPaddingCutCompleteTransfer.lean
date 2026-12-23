import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutCompleteProjection

/-! # Worst case recovery over all completions of selected low masks -/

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

variable {q : ℕ} [NeZero q]

variable {u : ℕ} [NeZero u]
local notation "PairMasks" => ShortMasks k u × ShortMasks k D
local notation "PairRows" => ShortRows k u × ShortRows k D

local notation "Tr" => ShortRows k (carryMod k) × ShortRows k D
local notation "Src" => carryWires k (carryMod k) (lowLength k) (upperLength k)


local notation "High" => ShortMasks k D
local notation "Rows" => ShortRows k D
local notation "Vec" => Fin m → Z

namespace Blur


noncomputable def completeRisk (g : ShortRows k q → Secret k) (p : Picks k)
    (h : u ∣ q) (b : ℕ) :=
  𝔼 A, if ∀ B, agreesBelow k p h B A → shortGood k g u b B then (0:ℝ) else 1

omit [NeZero u] in
theorem complete_transfer (hk : 1 ≤ k) (t b r : ℕ) (ht : 0 < t) (hu : t*u = D)
    (hq : t*q = D*D) (h : u ∣ q) (hr : t*(b+N) ≤ r) (f : System k → Secret k)
    (p : Picks k) :
    ∃ C, completeRisk k (f ∘ rescaleRows k t C ∘ extendRows k) p h b ≤ systemRisk k f p r := by
  have hd : q ∣ D*D := ⟨t,hq.symm.trans (Nat.mul_comm _ _)⟩
  obtain ⟨C,hc⟩ := fix_offset k t (fun A ↦
    if universalAt k f p r (restrictMasks k p A) then (0:ℝ) else 1)
  refine ⟨C,?_⟩
  unfold systemRisk completeRisk
  rw [← restrict_uniform k p,← project_average k hd]
  refine le_trans ?_ hc
  apply Finset.expect_le_expect
  intro A _
  by_cases ha : universalAt k f p r (restrictMasks k p (rescaleMasks k t C A))
  · rw [ite_eq_left ha]
    suffices ∀ B, agreesBelow k p h B (projectMasks k hd A) →
        shortGood k (f ∘ rescaleRows k t C ∘ extendRows k) u b B by
      rw [ite_eq_left this]
    intro B hb s e he
    apply ha _ (selected_match k t hu hq h hd C A p B hb s e) s
    let L : Coefficients k := fun j i ↦ ((B j i).val : ℕ)
    have hl : projectMasks k hd L = B := by
      funext j i
      simp only [L,projectMasks,map_natCast,ZMod.natCast_zmod_val]
    have heq := short_transform k t u hq hd C L s e
    rw [hl,rescale_rows k hk t u hu] at heq
    rw [heq]
    intro j
    have hb' := rescale_error_bound k t b ht C s (fun l ↦ e l)
      (fun l ↦ (centeredRepr_intCast_natAbs_le _).trans (he l))
    simpa only [equations,residual,add_sub_cancel_left] using (hb' j).trans hr
  rw [ite_eq_right ha]
  split <;> norm_num

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
