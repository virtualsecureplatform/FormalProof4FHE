import FormalProof4FHE.LWE.GSWOneCircularMarkerReportsCost

/-! # Read the marker bits after seeing the released key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MarkerReports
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

open MaskCoins (correction reader read draw release restore pay)
open ShiftReports (vote)

/-! ## The reader on completed keys -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index levelRow signal_product at_level at_public product)
variable (k : ℕ) {b l u h : ℕ} {δ : ℝ}
local notation "N" => dimension k
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "S" => StoredParity.Circuit.wires k
local notation "O" => StoredParity.Circuit.View k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "Body" => Affine.Body k
local notation "Pool" => Fin l ↪ Fin (dimension k)

local notation "Mask" => PlantedMasks.Mask k
local notation "Entry" => Fin (dimension k)
local notation "Coins" => Bits l

local notation "Aux" => Fin h ↪ Fin l

local notation "Marks" => Fin l ↪ Fin (count k)
local notation "Route" => StoredParity.Circuit.View k → (Fin h ↪ Fin l)
noncomputable def input (L : Pool) (p : Entry) (J : Marks) (X : Obs) (w : Coins) :=
  save (restore k L p J (release k L p J X) w)

theorem replay (L : Pool) (p : Entry) (hp : p ∉ Set.range L) (J : Marks)
    (A : Mask) (y : Body) (r w : Coins) :
    input k L p J (draw k L p J A r,y) w = save (draw k L p J A w,y) := by
  rw [input,MaskCoins.release_draw k L p hp]
  apply congrArg save
  refine Prod.ext ?_ rfl
  simp only [restore,draw,MaskCoins.replace]
  abel

def Stable (L : Pool) (p : Entry) (J : Marks) (ρ : Route) (D : offer) :=
  ∀ X w v, let e := ρ (input k L p J X w)
    let Y := input k L p J X (assign e w v)
    ρ Y = e ∧ vote D Y = vote D (input k L p J X w)

/-- A report may use the released masks and responses, followed by marker
requests. Changing all unread markers preserves the report and the result. -/
def Reads (L : Pool) (p : Entry) (J : Marks) (h t : ℕ) (B : ℝ) (D : offer) :=
  ∃ ρ : O → (Fin h ↪ Fin l),
    (∀ e, Builds S {fun X ↦ decide (ρ X ≠ e)} t) ∧
    Stable k L p J ρ D ∧
    (𝔼 w, ((Finset.univ.image (fun X ↦ ρ (input k L p J X w))).card : ℝ)) ≤ B

noncomputable def branch (ρ : Route) (D : offer) (e : Aux) : offer :=
  fun X ↦ if decide (ρ X ≠ e) then pure false else D X

theorem branch_gates {t : ℕ} (ρ : Route) (D : offer)
    (hd : Mixture S D b) (e : Aux) (he : Builds S {fun X ↦ decide (ρ X ≠ e)} t) :
    Mixture S (branch k ρ D e) (b+t+1) := by
  simpa only [Bool.false_eq_true,↓reduceIte,branch] using!
    RequestGates.mask_random hd he false

theorem branch_score (ρ : Route) (D : offer) (e : Aux) (X : Obs) :
    accept (rawTest (branch k ρ D e)) X =
      if ρ (save X) = e then vote D (save X) else 0 := by
  change vote (branch k ρ D e) (save X) = _
  by_cases he : ρ (save X) = e <;> simp [vote,branch,he]

end

/-! ## The possible reports are unchanged under each reported replacement -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index levelRow signal_product at_level at_public product)
variable (k : ℕ) {b l u h : ℕ} {δ : ℝ}
local notation "N" => dimension k
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "Body" => Affine.Body k
local notation "Pool" => Fin l ↪ Fin (dimension k)

local notation "Mask" => PlantedMasks.Mask k
local notation "Entry" => Fin (dimension k)
local notation "Coins" => Bits l

local notation "Aux" => Fin h ↪ Fin l
local notation "Hidden" => Bits h

local notation "Marks" => Fin l ↪ Fin (count k)
local notation "Route" => StoredParity.Circuit.View k → (Fin h ↪ Fin l)
theorem same_report (L : Pool) (p : Entry) (J : Marks) (ρ : Route) (D : offer)
    (hr : Stable k L p J ρ D) (X : Obs) (e : Aux) (w : Coins) (v : Hidden) :
    ρ (input k L p J X (assign e w v)) = e ↔ ρ (input k L p J X w) = e :=
  ShiftReports.reported k (fun r _ ↦ ρ (input k L p J X r))
    (fun _ r u ↦ (hr X r u).1) e w v (input k L p J X w)

theorem branch_fixed (L : Pool) (p : Entry) (hp : p ∉ Set.range L) (J : Marks)
    (ρ : Route) (D : offer) (hr : Stable k L p J ρ D) (w : Coins) (e : Aux)
    (v : Hidden) (A : Mask) (y : Body) :
    accept (rawTest (branch k ρ D e)) (draw k L p J A (assign e w v),y) =
      accept (rawTest (branch k ρ D e)) (draw k L p J A w,y) := by
  let X := (draw k L p J A w,y)
  have he (r : Coins) : save (draw k L p J A r,y) = input k L p J X r :=
    (replay k L p hp J A y w r).symm
  simp only [branch_score,he,same_report k L p J ρ D hr]
  by_cases h : ρ (input k L p J X w) = e
  · subst e
    rw [(hr X w v).2]
  simp [h]

noncomputable def live (L : Pool) (p : Entry) (J : Marks) (ρ : Route) (w : Coins) :=
  Finset.univ.image (fun X ↦ ρ (input k L p J X w))

theorem live_same (L : Pool) (p : Entry) (J : Marks) (ρ : Route) (D : offer)
    (hr : Stable k L p J ρ D) (e : Aux) (w : Coins) (v : Hidden) :
    e ∈ live k L p J ρ (assign e w v) ↔ e ∈ live k L p J ρ w := by
  simp only [live,Finset.mem_image,same_report k L p J ρ D hr]

theorem expansion (L : Pool) (p : Entry) (hp : p ∉ Set.range L) (J : Marks)
    (ρ : Route) (D : offer) (w : Coins) (A : Mask) (y : Body) :
    accept (rawTest D) (draw k L p J A w,y) =
      ∑ e, (if e ∈ live k L p J ρ w then (1 : ℝ) else 0) *
        accept (rawTest (branch k ρ D e)) (draw k L p J A w,y) := by
  have hm : ρ (save (draw k L p J A w,y)) ∈ live k L p J ρ w :=
    Finset.mem_image.mpr ⟨_,Finset.mem_univ _,
      congrArg ρ (replay k L p hp J A y w w)⟩
  rw [Finset.sum_eq_single (ρ (save (draw k L p J A w,y)))]
  · rw [branch_score,ite_eq_left rfl,ite_eq_left hm,one_mul]
    rfl
  · intro e _ h
    rw [branch_score,ite_eq_right (Ne.symm h),mul_zero]
  simp

end

/-! ## From observed transcripts to the average budget -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index levelRow signal_product at_level at_public product)
variable (k : ℕ) {b l u h : ℕ} {δ : ℝ}
local notation "offer" => ViewObserver k
local notation "S" => StoredParity.Circuit.wires k
local notation "Pool" => Fin l ↪ Fin (dimension k)

local notation "Entry" => Fin (dimension k)

local notation "Marks" => Fin l ↪ Fin (count k)
theorem budget (L : Pool) (p : Entry) (hp : p ∉ Set.range L) (J : Marks)
    {t : ℕ} {B : ℝ} (D : offer) (hd : Mixture S D b) (hD : Reads k L p J h t B D) :
    Weighted k L p J h 1 (b+t+1) B D := by
  obtain ⟨ρ,hg,hr,hb⟩ := hD
  let a := fun w e ↦ if e ∈ live k L p J ρ w then (1 : ℝ) else 0
  refine ⟨branch k ρ D,a,a,fun e ↦ branch_gates k ρ D hd e (hg e),
    expansion k L p hp J ρ D,?_,?_,?_⟩
  · intro w e v
    simp only [a,live_same k L p J ρ D hr]
    split <;> simp
  · exact fun w e ↦ ⟨fun _ ↦ 0,fun _ ↦ w,branch_fixed k L p hp J ρ D hr w e⟩
  · refine le_trans (Finset.expect_le_expect ?_) hb
    intro w _
    simp only [a,Finset.sum_boole]
    apply Nat.cast_le.mpr
    exact Finset.card_le_card fun _ h ↦ (Finset.mem_filter.mp h).2

end

end FormalProof4FHE.LWE.GSWOneCircular.MarkerReports
