import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlockMasks

/-! # Hardwiring unused low columns by averaging -/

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


set_option maxHeartbeats 500000 in
theorem patch_average (F : (PairMasks) → ℝ) :
    (𝔼 C, 𝔼 A, F (patch k C A)) = 𝔼 A, F A := by
  let swapCols := fun x : (PairMasks) × (PairMasks) ↦
    (patch k x.2 x.1,patch k x.1 x.2)
  have hs : Function.Involutive swapCols := by
    rintro ⟨C,A⟩
    have hc (X Y : PairMasks) : patch k (patch k X Y) (patch k Y X) = X := by
      refine Prod.ext ?_ rfl
      funext j i
      by_cases h : inBlock k i <;> simp [patch,h]
    exact Prod.ext (hc C A) (hc A C)
  let π : Equiv.Perm ((PairMasks) × (PairMasks)) := ⟨swapCols,swapCols,hs,hs⟩
  have he := Fintype.expect_equiv π (fun x ↦ F (patch k x.1 x.2))
    (fun x ↦ F x.2) (fun _ ↦ rfl)
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product] at he
  change (𝔼 C, 𝔼 A, F (patch k C A)) = 𝔼 _ : PairMasks, 𝔼 A, F A at he
  rw [Finset.expect_const Finset.univ_nonempty] at he
  exact he

theorem block_transfer (g : (PairRows) → Secret k) (p : Picks k)
    (hp : ∀ j, across k (p j)) (b : ℕ) :
    ∃ C, blockRisk k (g ∘ fillColumns k C) b ≤ allCarryRisk k g p b := by
  let F := fun A ↦ if allCarry k g p b A then (0:ℝ) else 1
  obtain ⟨C,_,hc⟩ := Finset.exists_min_image Finset.univ
    (fun C ↦ 𝔼 A, F (patch k C A)) Finset.univ_nonempty
  refine ⟨C,le_trans ?_ ((Finset.le_expect Finset.univ_nonempty hc).trans
    (patch_average k F).le)⟩
  apply Finset.expect_le_expect
  intro A _
  unfold F
  by_cases h : allCarry k g p b (patch k C A)
  · rw [ite_eq_left h,ite_eq_left (active_good k g p hp b C A h)]
  rw [ite_eq_right h]
  split <;> norm_num

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
