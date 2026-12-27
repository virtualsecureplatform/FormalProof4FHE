import FormalProof4FHE.LWE.GSWOneCircularSharedShiftSecurity

/-! # Average cost for conditional tests of the shifted batch -/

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

/-! ## Decomposing the acceptance probability on each batch -/

section

variable {α ι : Type} [Fintype α]

noncomputable def vote (D : α → ProbComp Bool) (a : α) :=
  Pr[= true | D a].toReal

theorem mean_sum [Fintype ι] (X : ProbComp α) (f : ι → α → ℝ) :
    expectation X (fun a ↦ ∑ i, f i a) = ∑ i, expectation X (f i) := by
  simp only [expectation, Finset.mul_sum]
  exact Finset.sum_comm

theorem mean_scale (X : ProbComp α) (c : ℝ) (D : α → ProbComp Bool) :
    expectation X (fun a ↦ c * vote D a) = c * score X D := by
  simp only [score,PartialSearch.event,expectation,vote,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem mean_vote (X : ProbComp α) (D : α → ProbComp Bool) : expectation X (vote D) = score X D := by
  simpa only [one_mul] using mean_scale X 1 D

end

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index levelRow signal_product at_level at_public product)
variable (k : ℕ) {b l u h : ℕ} {δ : ℝ}
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "O" => StoredParity.Circuit.View k
local notation "pub" => publicSamples k
local notation "idealView" => GSWOneCircular.ideal (native k) N pub
local notation "Pool" => Fin l ↪ Fin (dimension k)

local notation "Coins" => Bits l

noncomputable def drift (L : Pool) (w : Coins) (F : O → ℝ) :=
  expectation (view k L w) F - expectation idealView F

theorem scale (L : Pool) (w : Coins) (c : ℝ) (D : offer) :
    drift k L w (fun X ↦ c * vote D X) =
      c * (score (view k L w) D - score idealView D) := by
  rw [drift,mean_scale,mean_scale,mul_sub]

theorem row_estimate (L : Pool) (w : Coins) (D : offer) :
    |score (view k L w) D - score idealView D| ≤
      𝔼 s, loss k L (fun _ _ ↦ D) s w := by
  rw [SharedShift.score_view,← Finset.expect_const (Finset.univ_nonempty (α := Ks))
    (score idealView D),← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

theorem sum_bound {ι : Type} [Fintype ι] (L : Pool) (w : Coins)
    (D : offer) (F : ι → O → ℝ) (hF : ∀ X, vote D X = ∑ i, F i X) :
    |score (view k L w) D - score idealView D| ≤ ∑ i, |drift k L w (F i)| := by
  rw [← mean_vote,← mean_vote (D := D) idealView,show vote D = _ from funext hF,
    mean_sum,mean_sum,← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

end

/-! ## Bounding one report on the unread positions -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index levelRow signal_product at_level at_public product)
variable (k : ℕ) {b l u h : ℕ} {δ : ℝ}
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "S" => StoredParity.Circuit.wires k
local notation "O" => StoredParity.Circuit.View k
local notation "Pool" => Fin l ↪ Fin (dimension k)

local notation "Coins" => Bits l

local notation "Aux" => Fin h ↪ Fin l
local notation "Hidden" => Bits h
local notation "bill" => δ + (1/2:ℝ)^k

/-- On the completions of one fixed partial answer, the contribution of a
report is a signed multiple of one of b bounded observers. -/
def Local (b p : ℕ) (e : Aux) (w : Coins) (c : ℝ) (F : Coins → O → ℝ) :=
  ∃ D : Fin b → offer, ∃ z : Hidden → Fin b, ∃ a : Hidden → ℝ,
    (∀ i, Mixture S (D i) p) ∧ (∀ v, |a v| ≤ c) ∧
      ∀ v X, F (assign e w v) X = a v * vote (D (z v)) X

theorem cell (P : Polynomial ℕ) (hp : RowSwap.Price k u ((queryPoly P).eval k) b δ)
    (hδ : 0 ≤ δ) (L : Pool) (hl : 3*(u+k) ≤ h)
    (e : Aux) (w : Coins) (c : ℝ) (F : Coins → O → ℝ) (hF : Local k b (P.eval k) e w c F) :
    (𝔼 v, |drift k L (assign e w v) (F (assign e w v))|) ≤ c * (bill) := by
  obtain ⟨D,z,a,hD,ha,hf⟩ := hF
  have hc := (abs_nonneg _).trans (ha (fun _ ↦ false))
  let sel := fun (_ : Ks) (r : Coins) ↦ z (r ∘ e)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (restricted k P hp hδ L e w hl sel D hD) hc)
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun v _ ↦ ?_
  have he : assign e w v ∘ e = v := funext fun i ↦ assign_at _ _ _ _
  rw [show F (assign e w v) = _ from funext (hf v),scale,abs_mul]
  simp only [loss,sel,he]
  exact mul_le_mul (ha v) (row_estimate k L _ (D (z v))) (abs_nonneg _) hc

end

/-! ## The average cost of signed reports -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index levelRow signal_product at_level at_public product)
variable (k : ℕ) {b l u h : ℕ} {δ : ℝ}
local notation "O" => StoredParity.Circuit.View k
local notation "Pool" => Fin l ↪ Fin (dimension k)

local notation "Coins" => Bits l

local notation "Shared" => Bits l → ViewObserver k
local notation "bill" => δ + (1/2:ℝ)^k

/-- Each report can use its own observer on each set of completions.
The total cost is averaged over the supplied bit vector. -/
def Budget (h b p : ℕ) (B : ℝ) (D : Shared) :=
  ∃ F : (Fin h ↪ Fin l) → Coins → O → ℝ, ∃ C : Coins → (Fin h ↪ Fin l) → ℝ,
    (∀ w X, vote (D w) X = ∑ e, F e w X) ∧
    (∀ w e, Local k b p e w (C w e) (F e)) ∧
    (𝔼 w, ∑ e, C w e) ≤ B

theorem total (P : Polynomial ℕ) (hp : RowSwap.Price k u ((queryPoly P).eval k) b δ)
    (hδ : 0 ≤ δ) (L : Pool) (hl : 3*(u+k) ≤ h) (B : ℝ)
    (D : Shared) (hD : Budget k h b (P.eval k) B D) :
    |shared k L D - baseline k D| ≤ B * (bill) := by
  obtain ⟨F,C,hf,hc,hm⟩ := hD
  rw [shared,SharedShift.baseline,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ((Finset.expect_le_expect fun w _ ↦
    sum_bound k L w (D w) (fun e ↦ F e w) (hf w)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (by positivity))
  rw [Finset.expect_sum_comm,Finset.expect_sum_comm,Finset.sum_mul]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  rw [← MaskCoins.assign_uniform e (fun w ↦ |drift k L w (F e w)|),Finset.expect_mul]
  exact Finset.expect_le_expect fun w _ ↦ cell k P hp hδ L hl e w _ _ (hc w e)

end

end FormalProof4FHE.LWE.GSWOneCircular.ShiftReports
