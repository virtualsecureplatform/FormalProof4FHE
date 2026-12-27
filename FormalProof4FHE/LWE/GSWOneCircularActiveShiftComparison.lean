import FormalProof4FHE.LWE.GSWOneCircularActiveShiftSupport

/-! # Adaptive comparison with no bound on the number of reports -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ActiveShift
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
open NativeMoment (Free size_free positions positions_mem vary unchanged abs_power free_card
  Covers integrate_sign image_covers reserve order valid)
open ShiftReports (vote)
open ZeroLeaves (Supported)
open MaskCoins (read draw reader correction)
open NativeWord (ones)

/-! ## Recovering the unrestricted response from successful reports -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index levelRow signal_product at_level at_public product)
variable (k : ℕ) {b l u h : ℕ} {δ : ℝ}
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "O" => StoredParity.Circuit.View k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "idealView" => GSWOneCircular.ideal (native k) N pub

local notation "Coins" => Bits l

local notation "Plan" => Bool → Bits l → StoredParity.Circuit.View k → (Fin h ↪ Fin l)
local notation "Act" => Bool → Bits l → ViewObserver k
local notation "rsv" => NativeMoment.reserve k
theorem truncated (ρ : Plan) (D : Act) (y : Coins) (c : Bool) (w : Coins)
    (P : ProbComp O) :
    score P (gate k ρ D y false c w) ≤ score P (D c w) ∧
    score P (D c w) + score P (gate k ρ D y true c w) ≤
      score P (gate k ρ D y false c w) + 1 := by
  have h (X : O) : vote (D c w) X ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg,ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one⟩
  simp only [← ShiftReports.mean_vote]
  constructor
  · refine Finset.sum_le_sum fun X _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [gate_value]
    by_cases hs : Good rsv y (ρ c w X) <;> simp [hs,(h X).1]
  rw [← expectation_one P,← expectation_add,← expectation_add]
  refine Finset.sum_le_sum fun X _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  simp only [gate_value]
  by_cases hs : Good rsv y (ρ c w X) <;> simp [hs,(h X).2]

theorem arithmetic {x x₀ x₁ y y₀ y₁ : ℝ}
    (hx : x₀ ≤ x ∧ x+x₁ ≤ x₀+1) (hy : y₀ ≤ y ∧ y+y₁ ≤ y₀+1) :
    |x-y| ≤ |x₀-y₀| + |x₁-y₁| + (1-y₁) := by
  apply abs_sub_le_iff.mpr
  constructor
  · linarith [hx.2,hy.1,le_abs_self (x₀-y₀),neg_le_abs (x₁-y₁)]
  · linarith [hx.1,hy.2,neg_le_abs (x₀-y₀),abs_nonneg (x₁-y₁)]

noncomputable def failure (ρ : Plan) (y : Coins) (c : Bool) (w : Coins) :=
  𝔼 X : Obs, if Good rsv y (ρ c w (save X)) then (0 : ℝ) else 1

theorem absent (ρ : Plan) (D : Act) (y : Coins) (c : Bool) (w : Coins) :
    1 - score idealView (gate k ρ D y true c w) = failure k ρ y c w := by
  rw [ControlRequests.ideal_score]
  simp only [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  rw [← Finset.expect_const (Finset.univ_nonempty (α := Obs)) (1 : ℝ),
    ← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun X _ ↦ ?_
  change 1 - vote (gate k ρ D y true c w) (save X) = _
  by_cases hs : Good rsv y (ρ c w (save X)) <;> simp [gate_value,hs]

theorem restore_bound (ρ : Plan) (D : Act) (y : Coins) (c : Bool) (w : Coins)
    (s : Ks) (Z : Obs) :
    |run (fresh k) s Z (rawTest (D c w)) - score idealView (D c w)| ≤
      |run (fresh k) s Z (rawTest (gate k ρ D y false c w)) -
        score idealView (gate k ρ D y false c w)| +
      |run (fresh k) s Z (rawTest (gate k ρ D y true c w)) -
        score idealView (gate k ρ D y true c w)| + failure k ρ y c w := by
  simp only [← ZeroLeaves.to_pay]
  rw [← absent k ρ D]
  exact arithmetic (truncated k ρ D y c w _) (truncated k ρ D y c w _)

end

/-! ## Combining the two supported tests and the missing reports -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index levelRow signal_product at_level at_public product)
variable (k : ℕ) {b l u h : ℕ} {δ : ℝ}
local notation "N" => dimension k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "idealView" => GSWOneCircular.ideal (native k) N pub
local notation "fee" => (1/2:ℝ)^k
local notation "Body" => Affine.Body k
local notation "Pool" => Fin l ↪ Fin (dimension k)

local notation "Test" => HelperEntropy.Observation k → ProbComp Bool
local notation "Coins" => Bits l

local notation "delta" => Bits (dimension k) → Bits l → Affine.Body k

local notation "Plan" => Bool → Bits l → StoredParity.Circuit.View k → (Fin h ↪ Fin l)
local notation "Act" => Bool → Bits l → ViewObserver k
local notation "Tag" => Bits (dimension k) → Bool
local notation "rsv" => NativeMoment.reserve k
theorem absent_average (L : Pool) (ρ : Plan) (hh : 3*(rsv+k) ≤ h) (c : Bool) :
    (𝔼 y, 𝔼 s, failure k ρ y c (coins L y s)) ≤ fee := by
  unfold failure
  rw [Finset.expect_comm]
  conv_lhs =>
    arg 2; ext s; rw [Finset.expect_comm]
  rw [Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro X _
  rw [Finset.expect_comm]
  exact miss_coins L hh (fun w ↦ ρ c w (save X))

theorem tag_average (L : Pool) (ρ : Plan) (hh : 3*(rsv+k) ≤ h) (c : Tag) :
    (𝔼 y, 𝔼 s, failure k ρ y (c s) (coins L y s)) ≤ fee + fee := by
  refine le_trans ?_
    (add_le_add (absent_average k L ρ hh false) (absent_average k L ρ hh true))
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun y _ ↦ ?_
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  have h0 (b : Bool) : 0 ≤ failure k ρ y b (coins L y s) := by
    apply Finset.expect_nonneg
    intro X _
    split <;> norm_num
  cases c s
  · exact le_add_of_nonneg_right (h0 _)
  · exact le_add_of_nonneg_left (h0 _)

theorem trial {a p : ℕ} (he : ZeroLeaves.Price k (p+a+1) δ) (hu : rsv ≤ N)
    (L : Pool) (V : delta) (y : Coins) (hv : Realizes k L y (fun s ↦ V s (coins L y s)))
    (ρ : Plan) (hg : Tests k rsv a ρ) (D : Act) (hd : ∀ c r, Mixture S (D c r) p)
    (hs : Stable k ρ D) (c : Tag) (hc : ConstantOn k L y c) :
    (𝔼 s, |run (fresh k) s (0,V s (coins L y s)) (rawTest (D (c s) (coins L y s))) -
      score idealView (D (c s) (coins L y s))|) ≤
      δ + δ + 𝔼 s, failure k ρ y (c s) (coins L y s) := by
  obtain ⟨Z,hZ,hv⟩ := hv
  let f := fun z s ↦ gate k ρ D y z (c s) (coins L y s)
  have ht (z : Bool) :=
    he (f z) Z (fun s ↦ gate_size k ρ hg D hd y z _ _) (gate_support k L y hu ρ D hs z c hc Z hZ)
  refine le_trans ?_ (add_le_add (add_le_add (ht false) (ht true)) le_rfl)
  rw [← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  have hr := restore_bound k ρ D y (c s) (coins L y s) s (Z s)
  have hz (T : Test) : run (fresh k) s (Z s) T =
      run (fresh k) s (0,V s (coins L y s)) T := by
    dsimp only at hv
    rw [← hv s]
    exact MaskCoins.translate k s _ _ T
  rw [hz] at hr
  exact hr

theorem compare {a p : ℕ} (he : ZeroLeaves.Price k (p+a+1) δ) (hu : rsv ≤ N)
    (L : Pool) (V : delta) (hv : ∀ y, Realizes k L y (fun s ↦ V s (coins L y s)))
    (ρ : Plan) (hh : 3*(rsv+k) ≤ h) (hg : Tests k rsv a ρ)
    (D : Act) (hd : ∀ c r, Mixture S (D c r) p)
    (hs : Stable k ρ D) (c : Tag) (hc : ∀ y, ConstantOn k L y c) :
    (𝔼 s, 𝔼 r, |run (fresh k) s (0,V s r) (rawTest (D (c s) r)) -
      score idealView (D (c s) r)|) ≤ δ + δ + (fee + fee) := by
  rw [MaskCoins.coins_uniform L]
  refine le_trans (Finset.expect_le_expect
    (fun y _ ↦ trial k he hu L V y (hv y) ρ hg D hd hs c (hc y))) ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add le_rfl (tag_average k L ρ hh c)

end

/-! ## Adaptive disclosure without a bound on the number of reports -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index levelRow signal_product at_level at_public product)
variable (k : ℕ) {b l u h : ℕ} {δ : ℝ}
local notation "N" => dimension k
local notation "S" => StoredParity.Circuit.wires k
local notation "O" => StoredParity.Circuit.View k
local notation "fee" => (1/2:ℝ)^k
local notation "Pool" => Fin l ↪ Fin (dimension k)

local notation "Coins" => Bits l

local notation "Shared" => Bits l → ViewObserver k

local notation "rsv" => NativeMoment.reserve k
/-- After seeing the batch and the answers already read, the observer
reports h positions that it has left unread. Only a threshold test is
needed for the entries of the report that lie in a fixed set. -/
def Reads (h a : ℕ) (D : Shared) :=
  ∃ E : Coins → O → (Fin h ↪ Fin l),
    Tests k rsv a (fun _ ↦ E) ∧ Stable k (fun _ ↦ E) (fun _ ↦ D)

theorem bound {p a : ℕ} (he : ZeroLeaves.Price k (p+a+1) δ) (hu : rsv ≤ N)
    (L : Pool) (hh : 3*(rsv+k) ≤ h) (D : Shared)
    (hd : ∀ w, Mixture S (D w) p) (hr : Reads k h a D) :
    |SharedShift.shared k L D - SharedShift.baseline k D| ≤ δ + δ + (fee + fee) := by
  obtain ⟨E,hg,hs⟩ := hr
  have ht := compare k he hu L (phase k L) (raw k L) _ hh hg (fun _ ↦ D)
    (fun _ ↦ hd) hs (fun _ ↦ false) (fun _ _ _ _ ↦ rfl)
  refine (SharedShift.differ k L D).trans ?_
  rw [Finset.expect_comm]
  simp only [SharedShift.loss_eq,← ControlRequests.ideal_score]
  exact ht

end

end FormalProof4FHE.LWE.GSWOneCircular.ActiveShift
