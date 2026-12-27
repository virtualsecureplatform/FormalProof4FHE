import FormalProof4FHE.LWE.GSWOneCircularShiftReportsSecurity

/-! # Averaging over completions of a partially observed marker vector -/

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

/-! ## Charging only the unread marker bits -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index levelRow signal_product at_level at_public product)
variable (k : ℕ) {b l u h : ℕ} {δ : ℝ}
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "pub" => publicSamples k
local notation "idealView" => GSWOneCircular.ideal (native k) N pub
local notation "Body" => Affine.Body k
local notation "Pool" => Fin l ↪ Fin (dimension k)

local notation "Entry" => Fin (dimension k)
local notation "Coins" => Bits l

local notation "delta" => Bits (dimension k) → Bits l → Affine.Body k
local notation "tryAt" => Bits (dimension k) → Bits l → HelperEntropy.Observation k → ProbComp Bool

local notation "Aux" => Fin h ↪ Fin l
local notation "Hidden" => Bits h
local notation "bill" => δ + (1/2:ℝ)^k

local notation "Marks" => Fin l ↪ Fin (count k)
theorem restricted {t : ℕ} (ha : RowSwap.Price k u t b δ) (hδ : 0 ≤ δ)
    (L : Pool) (hl : 3*(u+k) ≤ h) (V : delta) (T : tryAt)
    (ht : MaskCoins.Eligible k L u b t V T) (e : Aux) (w : Coins) :
    (𝔼 v, 𝔼 s, pay k L V T s (assign e w v)) ≤ bill := by
  let f := fun s v ↦ pay k L V T s (assign e w v)
  have he (y : Hidden) :
      (𝔼 s, f s (coins (e.trans L) y s)) ≤ δ + NativeWord.penalty u y := by
    by_cases hy : u ≤ (NativeWord.ones y).card
    · obtain ⟨a,hx⟩ := NativeWord.select y hy
      rw [← MaskCoins.assign_uniform ((a.trans e).trans L)]
      refine le_add_of_le_of_nonneg ?_ (by unfold NativeWord.penalty; positivity)
      refine Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_
      have hc := MaskCoins.conditional k ha L V T ht (SharedShift.expand L e s w y) s
        (a.trans e) (SharedShift.agrees L e s w y a hx)
      simpa only [SharedShift.match_bits] using hc
    have hu := NativeWord.penalty_large _ (show (NativeWord.ones y).card ≤ u from le_of_not_ge hy)
    refine Finset.expect_le Finset.univ_nonempty fun s _ ↦
      le_trans ?_ (le_add_of_nonneg_of_le hδ hu)
    exact ControlSlots.unit_gap (NativeParity.run_range _ _ _ _) (ControlSlots.prob _ _)
  change (𝔼 v, 𝔼 s, f s v) ≤ _
  rw [Finset.expect_comm,MaskCoins.coins_uniform (e.trans L) f]
  refine (Finset.expect_le_expect fun y _ ↦ he y).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add le_rfl (NativeWord.penalty_le hl)

noncomputable def cost (L : Pool) (p : Entry) (J : Marks) (D : offer) (w : Coins) :=
  𝔼 s, pay k L (correction k p J) (reader k L p J D) s w

theorem total_cost (L : Pool) (p : Entry) (hp : p ∉ Set.range L) (J : Marks) (D : offer) :
    NativeProtocol.realGap k D ≤ 𝔼 w, cost k L p J D w := by
  have h : MaskCoins.Reduced k L p J D id := fun _ _ _ ↦ rfl
  rw [NativeProtocol.realGap,Complement.real_score,← Finset.expect_const
    (Finset.univ_nonempty (α := Ks)) (score idealView D),← Finset.expect_sub_distrib]
  simp only [cost]
  rw [Finset.expect_comm (f := fun w s ↦ pay k L (correction k p J) (reader k L p J D) s w)]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect ?_)
  intro s _
  rw [← observe_mark,← MaskCoins.real k L p hp J D _ h,← MaskCoins.ideal k L p hp J D _ h s,
    ← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

end

/-! ## Reducing a report to the distinct completions it can use -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index levelRow signal_product at_level at_public product)
variable (k : ℕ) {b l u h : ℕ} {δ : ℝ}
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "S" => StoredParity.Circuit.wires k
local notation "fair" => ($ᵗ (HelperEntropy.Observation k))
local notation "sample" => Tangent.Twin.fixed (fresh k) (count k)
local notation "Pool" => Fin l ↪ Fin (dimension k)

local notation "Entry" => Fin (dimension k)
local notation "Coins" => Bits l

local notation "Aux" => Fin h ↪ Fin l
local notation "Hidden" => Bits h
local notation "bill" => δ + (1/2:ℝ)^k

local notation "Marks" => Fin l ↪ Fin (count k)
local notation "jointCost" P:arg => queryPoly (queryPoly P)
/-- Equality on completions also holds after correcting the body. -/
theorem same_votes (L : Pool) (p : Entry) (J : Marks) (D : offer)
    (r w : Coins) (h : ∀ A z, accept (rawTest D) (draw k L p J A r,z) =
        accept (rawTest D) (draw k L p J A w,z)) (s : Ks) (X : Obs) :
    vote (reader k L p J D s r) X = vote (reader k L p J D s w) X := by
  exact h X.1 (X.2 - correction k p J s (read k p J X.1))

theorem local_bound (P : Polynomial ℕ)
    (ha : RowSwap.Price k u ((jointCost P).eval k) b δ) (hδ : 0 ≤ δ)
    (L : Pool) (hl : 3*(u+k) ≤ h) (p : Entry) (hp : p ∉ Set.range L)
    (J : Marks) (D : offer) (hd : Mixture S D (P.eval k))
    (e : Aux) (w : Coins) (z : Hidden → Fin b) (m : Fin b → Coins)
    (hm : ∀ v A y, accept (rawTest D) (draw k L p J A (assign e w v),y) =
      accept (rawTest D) (draw k L p J A (m (z v)),y)) :
    (𝔼 v, cost k L p J D (assign e w v)) ≤ bill := by
  let c := fun r : Coins ↦ z (r ∘ e)
  refine le_trans ?_ (restricted k ha hδ L hl _ _
    (MaskCoins.short k P D hd L p hp J c m) e w)
  refine le_of_eq (Finset.expect_congr rfl fun v _ ↦ ?_)
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  have hc : c (assign e w v) = z v := congrArg z (funext fun _ ↦ assign_at _ _ _ _)
  have hv := same_votes k L p J D _ _ (hm v) s
  simp only [vote] at hv
  simp only [pay,hc,run,score,PartialSearch.event,hv]

theorem split {ι : Type} [Fintype ι] (L : Pool) (p : Entry) (J : Marks) (D : offer)
    (w : Coins) (F : ι → offer) (a : ι → ℝ)
    (ha : ∀ A y, accept (rawTest D) (draw k L p J A w,y) =
      ∑ i, a i * accept (rawTest (F i)) (draw k L p J A w,y)) :
    cost k L p J D w ≤ ∑ i, |a i| * cost k L p J (F i) w := by
  simp only [cost,Finset.mul_expect,← Finset.expect_sum_comm]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  let Z : Obs := (0,phase k L s w + correction k p J s w)
  have he (X : Obs) : Sketch.accept (reader k L p J D s w X) =
      ∑ i, a i * Sketch.accept (reader k L p J (F i) s w X) :=
    ha X.1 (X.2 - correction k p J s (read k p J X.1))
  change |Sketch.score (sample s) (fun X ↦ reader k L p J D s w (X + Z)) -
    Sketch.score fair (reader k L p J D s w)| ≤ _
  rw [Sketch.linear _ _ a (fun i X ↦ reader k L p J (F i) s w (X + Z))
    (fun X ↦ he (X + Z)),Sketch.linear _ _ a (fun i ↦ reader k L p J (F i) s w) he,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [← mul_sub,abs_mul]
  rfl

end

/-! ## An average budget for reports and codes on the unread bits -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index levelRow signal_product at_level at_public product)
variable (k : ℕ) {b l u h : ℕ} {δ : ℝ}
local notation "offer" => ViewObserver k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "S" => StoredParity.Circuit.wires k
local notation "Pool" => Fin l ↪ Fin (dimension k)

local notation "Entry" => Fin (dimension k)
local notation "Coins" => Bits l

local notation "bill" => δ + (1/2:ℝ)^k

local notation "Marks" => Fin l ↪ Fin (count k)
local notation "jointCost" P:arg => queryPoly (queryPoly P)
def Weighted (L : Pool) (p : Entry) (J : Marks)
    (h b t : ℕ) (B : ℝ) (D : offer) :=
  ∃ F : (Fin h ↪ Fin l) → offer, ∃ a C : Coins → (Fin h ↪ Fin l) → ℝ,
    (∀ e, Mixture S (F e) t) ∧
    (∀ w A y, accept (rawTest D) (draw k L p J A w,y) =
      ∑ e, a w e * accept (rawTest (F e)) (draw k L p J A w,y)) ∧
    (∀ w e v, |a (assign e w v) e| ≤ C w e) ∧
    (∀ w e, ∃ z : Bits h → Fin b, ∃ m : Fin b → Coins,
      ∀ v A y, accept (rawTest (F e)) (draw k L p J A (assign e w v),y) =
        accept (rawTest (F e)) (draw k L p J A (m (z v)),y)) ∧
    (𝔼 w, ∑ e, C w e) ≤ B

theorem bound (P : Polynomial ℕ) (ha : RowSwap.Price k u ((jointCost P).eval k) b δ)
    (hδ : 0 ≤ δ) (L : Pool) (hl : 3*(u+k) ≤ h) (p : Entry) (hp : p ∉ Set.range L)
    (J : Marks) {B : ℝ} (D : offer) (hd : Weighted k L p J h b (P.eval k) B D) :
    NativeProtocol.realGap k D ≤ B * (bill) := by
  obtain ⟨F,a,C,hf,hw,hc,hz,hm⟩ := hd
  refine (total_cost k L p hp J D).trans ((Finset.expect_le_expect fun w _ ↦
    split k L p J D w F (a w) (hw w)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (by positivity))
  rw [Finset.expect_sum_comm,Finset.expect_sum_comm,Finset.sum_mul]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  rw [← MaskCoins.assign_uniform e (fun w ↦ |a w e| * cost k L p J (F e) w),
    Finset.expect_mul]
  refine Finset.expect_le_expect fun w _ ↦ ?_
  obtain ⟨z,m,he⟩ := hz w e
  have ht := (abs_nonneg _).trans (hc w e fun _ ↦ false)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (local_bound k P ha hδ L hl p hp J _ (hf e) e w z m he) ht)
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun v _ ↦ mul_le_mul_of_nonneg_right (hc w e v) ?_
  exact Finset.expect_nonneg fun _ _ ↦ abs_nonneg _

end

end FormalProof4FHE.LWE.GSWOneCircular.MarkerReports
