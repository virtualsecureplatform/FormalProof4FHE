import FormalProof4FHE.LWE.GSWOneCircularShiftReportsCost

/-! # Choosing unread bits after seeing the batch -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ShiftReports
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open NativePublic (run)
open NativeParity (accept)
open Tangent.Clique.Direct
open NativeShift (shifted shifted_gates shift_ideal)
open MaskCoins (stamp phase signal assign assign_at assign_out coins coins_at)
open StoredParity.Circuit (Circular)
open SharedShift (Reads Stable loss restricted loss_eq observed shared baseline view gap independent
  Reader Layout SmallAt Enough undo undo_size score_undo baseline_undo upper_gap random_bound
  small all_ok small_ok)

/-! ## Selecting the unread positions after seeing the entire batch -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index levelRow signal_product at_level at_public product)
variable (k : ℕ) {b l u h : ℕ} {δ : ℝ}
local notation "offer" => ViewObserver k
local notation "S" => StoredParity.Circuit.wires k
local notation "O" => StoredParity.Circuit.View k

local notation "Coins" => Bits l

local notation "Shared" => Bits l → ViewObserver k
local notation "Aux" => Fin h ↪ Fin l
local notation "Hidden" => Bits h

local notation "Route" => Bits l → StoredParity.Circuit.View k → (Fin h ↪ Fin l)

def StableAt (ρ : Route) := ∀ X, Stable (fun w ↦ ρ w X)

noncomputable def branches (ρ : Route) (w : Coins) :=
  (Finset.univ.image (ρ w)).card

noncomputable def part (D : Shared) (ρ : Route) (e : Aux) (w : Coins) (X : O) :=
  if ρ w X = e then vote (D w) X else 0

/-- Only the selected report contributes. Within each set of completions,
a bounded label may still select a different conditional test. -/
def Reports (h b p : ℕ) (B : ℝ) (D : Shared) :=
  ∃ ρ : Coins → O → (Fin h ↪ Fin l), StableAt k ρ ∧
    (𝔼 w, (branches k ρ w : ℝ)) ≤ B ∧
    ∀ w e, ∃ A : Fin b → offer, ∃ z : Bits h → Fin b, (∀ i, Mixture S (A i) p) ∧
      ∀ v, part k D ρ e (assign e w v) = vote (A (z v))

theorem reported (ρ : Route) (hr : StableAt k ρ) (e : Aux) (w : Coins) (v : Hidden) (X : O) :
    ρ (assign e w v) X = e ↔ ρ w X = e := by
  constructor
  · intro h
    have hs := hr X (assign e w v) (w ∘ e)
    change ρ (assign (ρ (assign e w v) X) (assign e w v) (w ∘ e)) X =
      ρ (assign e w v) X at hs
    rw [h,show assign e (assign e w v) (w ∘ e) = w by
      funext j
      by_cases hj : j ∈ Set.range e
      · obtain ⟨i,rfl⟩ := hj
        rw [assign_at]
        rfl
      simp only [assign_out e _ _ j hj]] at hs
    exact hs
  · intro h
    have hs := hr X w v
    change ρ (assign (ρ w X) w v) X = ρ w X at hs
    rw [h] at hs
    exact hs

theorem covered (D : Shared) {p : ℕ} {B : ℝ} (hD : Reports k h b p B D) :
    Budget k h b p B D := by
  obtain ⟨ρ,hr,hb,ht⟩ := hD
  let live := fun w ↦ Finset.univ.image (ρ w)
  let C := fun w e ↦ if e ∈ live w then (1 : ℝ) else 0
  refine ⟨part k D ρ,C,?_,?_,?_⟩
  · intro w X
    simp only [part,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
  · intro w e
    obtain ⟨A,z,ha,he⟩ := ht w e
    have hc : 0 ≤ C w e := by unfold C; split <;> simp
    refine ⟨A,z,fun _ ↦ C w e,ha,fun _ ↦ le_of_eq (abs_of_nonneg hc),?_⟩
    intro v X
    by_cases h : e ∈ live w
    · rw [he,show C w e = 1 by simp [C,h],one_mul]
    have hh : ρ w X ≠ e := fun hg ↦ h (Finset.mem_image.mpr ⟨X,Finset.mem_univ _,hg⟩)
    rw [part,ite_eq_right (mt (reported k ρ hr e w v X).mp hh),show C w e = 0 by simp [C,h],zero_mul]
  · refine le_trans (Finset.expect_le_expect ?_) hb
    intro w _
    simp only [C,Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,branches,live,le_refl]

end

/-! ## Gate counts for tests of the actual report -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index levelRow signal_product at_level at_public product)
variable (k : ℕ) {b l u h : ℕ} {δ : ℝ}
local notation "offer" => ViewObserver k
local notation "S" => StoredParity.Circuit.wires k
local notation "O" => StoredParity.Circuit.View k

local notation "Coins" => Bits l

local notation "Shared" => Bits l → ViewObserver k
local notation "Aux" => Fin h ↪ Fin l
local notation "Hidden" => Bits h

local notation "Route" => Bits l → StoredParity.Circuit.View k → (Fin h ↪ Fin l)

/-- The reader gets the batch, then examines the supplied bits. Keeping
all examined bits fixed preserves its report and acceptance probability. -/
def ReadsAfter (h p : ℕ) (B : ℝ) (D : Shared) :=
  ∃ ρ : Coins → O → (Fin h ↪ Fin l), StableAt k ρ ∧
    (𝔼 w, (branches k ρ w : ℝ)) ≤ B ∧
    (∀ w e, Builds S {fun X ↦ decide (ρ w X ≠ e)} p) ∧
    ∀ w X v, vote (D (assign (ρ w X) w v)) X = vote (D w) X

theorem part_fixed (D : Shared) (ρ : Route) (hr : StableAt k ρ)
    (hd : ∀ w X v, vote (D (assign (ρ w X) w v)) X = vote (D w) X)
    (w : Coins) (e : Aux) (v : Hidden) :
    part k D ρ e (assign e w v) = part k D ρ e w := by
  funext X
  simp only [part,reported k ρ hr]
  by_cases he : ρ w X = e
  · subst e
    rw [hd]
  simp [he]

theorem reader {p t : ℕ} {B : ℝ} (D : Shared) (hd : ∀ w, Mixture S (D w) p)
    (hD : ReadsAfter k h t B D) :
    Reports k h 1 (p+t+1) B D := by
  obtain ⟨ρ,hr,hb,hg,he⟩ := hD
  refine ⟨ρ,hr,hb,?_⟩
  intro w e
  let A : offer := fun X ↦ if decide (ρ w X ≠ e) then pure false else D w X
  refine ⟨fun _ ↦ A,fun _ ↦ 0,fun _ ↦ ?_,?_⟩
  · simpa only [Bool.false_eq_true,↓reduceIte,A] using!
      RequestGates.mask_random (hd w) (hg w e) false
  intro v
  rw [part_fixed k D ρ hr he]
  funext X
  by_cases hx : ρ w X = e <;> simp [part,A,hx,vote]

theorem budget_of_reader {p t : ℕ} {B : ℝ} (D : Shared) (hd : ∀ w, Mixture S (D w) p)
    (hD : ReadsAfter k h t B D) :
    Budget k h 1 (p+t+1) B D :=
  covered k D (reader k D hd hD)

end

end FormalProof4FHE.LWE.GSWOneCircular.ShiftReports
