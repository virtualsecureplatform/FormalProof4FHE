import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedEndpoint

/-! # Resampling a secret uniformly with a fixed label -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash LatticeCrypto
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows (Mask narrowBox)
open TFHE.NoiseBounds
open scoped Classical
variable (k : ℕ)

local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "Rad" => wideRadius k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "V" => Fin N → R

open Sum (inl inr)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has BatchSize)
open IntervalCover.Circuit.Gates.Validation (residue residueCost)
open GSWQuadraticPreimageGSW
local notation "W" => width k
local notation "sig" => StoredParity.signal (native k) pub
local notation "col" => Fin.natAdd (publicSamples k)

open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Restriction
open Worst.Fragile (prefixTest prefixResponse prefix_menu)
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)
local notation "g" => native k
variable {r : ℕ → ℕ} (e : LayoutAt r k)
local notation "Ext" => Masks (modulus k) (N - r k) M
local notation "L" => HalfAt r k
local notation "U" => Bits (r k)
local notation "Y" => Bits (N - r k)
local notation "merge" => Restriction.join e Bool
local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g pub

variable {X I : Type} [Fintype X] (κ : X → I)

noncomputable def cell (i : I) := Finset.univ.filter fun x ↦ κ x = i
noncomputable def paired (f : X → X → ℝ) :=
  𝔼 s, 𝔼 t ∈ cell κ (κ s), f s t

theorem cell_nonempty (s : X) : (cell κ (κ s)).Nonempty :=
  ⟨s,by simp [cell]⟩

theorem paired_first (f : X → ℝ) : paired κ (fun s _ ↦ f s) = 𝔼 s, f s := by
  unfold paired
  exact Finset.expect_congr rfl fun s _ ↦ Finset.expect_const (cell_nonempty κ s) _

theorem exchange (f : X → X → ℝ) : paired κ f = paired κ (fun s t ↦ f t s) := by
  unfold paired
  simp only [Finset.expect_eq_sum_div_card,cell,Finset.sum_div,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h : κ t = κ s
  · simp [h]
  simp [h,Ne.symm h]

theorem best_label [Fintype I] [Nonempty X] (f : X → X → ℝ) :
    ∃ book : I → X, paired κ f ≤ 𝔼 s, f s (book (κ s)) := by
  let v := fun i t ↦ ∑ s ∈ cell κ i, f s t
  choose book _ hb using fun i ↦ Finset.exists_max_image Finset.univ (v i) Finset.univ_nonempty
  refine ⟨book,?_⟩
  unfold paired
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Finset.sum_fiberwise Finset.univ κ,← Finset.sum_fiberwise Finset.univ κ
    (fun s ↦ f s (book (κ s)))]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : (cell κ i).Nonempty
  · have he : (∑ s ∈ cell κ i, 𝔼 t ∈ cell κ (κ s), f s t) =
        ∑ s ∈ cell κ i, 𝔼 t ∈ cell κ i, f s t := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [(Finset.mem_filter.mp hs).2]
    have hr : (∑ s ∈ cell κ i, f s (book (κ s))) = v i (book i) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [(Finset.mem_filter.mp hs).2]
    change (∑ s ∈ cell κ i, 𝔼 t ∈ cell κ (κ s), f s t) ≤
      ∑ s ∈ cell κ i, f s (book (κ s))
    rw [he,hr,← Finset.expect_sum_comm]
    exact Finset.expect_le hi (fun t _ ↦ hb i t (Finset.mem_univ _))
  unfold cell at hi
  simp [Finset.not_nonempty_iff_eq_empty.mp hi]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
