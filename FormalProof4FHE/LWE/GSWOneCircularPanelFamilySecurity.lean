import FormalProof4FHE.LWE.GSWOneCircularPanelFamilyOverlap

/-! # A matrix criterion for the original fresh GSW distribution -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PanelFamily
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open FreeSet (aux)
open PrecisionBudget (span)
open FreeSet (amount)
open UniformCharge (eval raw)
open PairMarkers (stored)
open GroupOffsets (reaction)
open UniformCharge (independent original)
open PairBalance (test)
open LabeledProjection (Simulates)
open IntervalDepth (observe)
open SparseSigns (high)

/-! ## An indexed comparison on the stored view -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "m" => amount k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "µ" => noise k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Ks" => Bits (dimension k)
local notation "toll" => IntervalBits.loss k (width (FreeSet.index k))
local notation "fee" => IntervalFifteen.price k
local notation "sets" => PositiveSet.sets k

def Bound (b : ℕ) (δ : ℝ) :=
  ∀ (D : ↥sets → offer),
    (∀ A, Mixture wire (D A) b) →
    (∀ t, Energy k (fun A : ↥sets ↦ FreshSphere.flip t A.val) D (K^m)) →
      (𝔼 A : ↥sets, |reaction k (D A) (-ActiveProducts.correction k A.val)|) ≤ δ

theorem finite (hk : FreeSet.Ready k) (hs : 4*m ≤ span k) {b : ℕ} {ε : ℝ}
    (hc : ∀ F : offer, Mixture wire F b → Simulates k F ε) : Bound k b (fee ε + toll) := by
  intro D hd he
  have ht := SparseSigns.budget k hk hs (le_refl (K^m))
  have : Nonempty sets := IntervalOrder.nonempty k (PositiveSet.plenty k hk)
  refine le_trans ?_ (average_sets k ht (fun _ _ _ ↦ true) D he (fun A ↦ hc _ (hd A)))
  refine Finset.expect_le_expect fun A _ ↦ ?_
  rw [reaction,SecretFilter.translated_eq]
  conv_lhs => rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty (score fair (D A)),
    ← Finset.expect_sub_distrib]
  simpa only [high,SparseSigns.positive,NativeParity.offset,vecMul_zero,sub_zero,add_zero] using
    (Finset.abs_expect_le Finset.univ (fun s ↦
      observe k µ (D A) s (sig s + -ActiveProducts.correction k A.val) - score fair (D A)))

theorem low_rank {b : ℕ} {δ : ℝ} (hu : Bound k b δ)
    (D : ↥sets → offer) (hd : ∀ A, Mixture wire (D A) b)
    (hr : Rank k D (K^m)) :
    (𝔼 A : ↥sets, |reaction k (D A) (-ActiveProducts.correction k A.val)|) ≤ δ :=
  hu D hd fun t ↦ via_rank k (FreeSet.injective t) hr

end

theorem uniform (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ᶠ i in atTop, Bound i (P.eval i) (δ i) := by
  obtain ⟨ε,he,hc⟩ := LabeledProjection.family hl P
  refine ⟨_,negligible_ofReal_add (IntervalFifteen.price_small he) ActiveProducts.loss_small,?_⟩
  filter_upwards [FreeSet.ready,FreeSet.sparsity 4] with i hi hs
  exact finite i hi hs (hc i)

/-! ## Undoing the selected shift by an indexed test -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "m" => amount k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)
local notation "ideal" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "sets" => PositiveSet.sets k

theorem raw_gap (A : ↥sets) (F : offer) :
    reaction k F (-ActiveProducts.correction k A.val) =
      expectation (raw k) (fun x ↦ eval k F (x+UniformCharge.shift k A)) - 𝔼 x, eval k F x := by
  rw [reaction,independent,SecretFilter.translated,← original]
  refine congrArg (fun a : ℝ ↦ a - score fair F) ?_
  apply congrArg (expectation (raw k))
  funext x
  simp only [eval,NativeShift.shifted,IntervalCover.Circuit.Gates.Decode.unpack,
    readView_storeTranscript,UniformCharge.shift]

noncomputable def undo (F : offer) (A : ↥sets) :=
  NativeShift.shifted k F (-UniformCharge.shift k A)

theorem undo_gap (F : offer) (A : ↥sets) :
    reaction k (undo k F A) (-ActiveProducts.correction k A.val) =
      score realView F - score fair F := by
  rw [raw_gap,independent,undo,NativeShift.shift_ideal,← original]
  refine congrArg (fun a : ℝ ↦ a - score fair F) ?_
  apply congrArg (expectation (raw k))
  funext x
  simp only [eval,NativeShift.shifted,IntervalCover.Circuit.Gates.Decode.unpack,
    readView_storeTranscript,add_neg_cancel_right]

/-- Apply the test after undoing the selected product shift. The row
for A contributes only its Walsh coefficient at t with A flipped. -/
def Fits (F : offer) :=
  ∀ t, Energy k (fun A : ↥sets ↦ FreshSphere.flip t A.val) (undo k F) (K^m)

theorem rank (F : offer) (h : Rank k (undo k F) (K^m)) : Fits k F :=
  fun t ↦ via_rank k (FreeSet.injective t) h

theorem original_bound (hk : FreeSet.Ready k) (P : Polynomial ℕ) {δ : ℝ}
    (hu : Bound k ((queryPoly P).eval k) δ)
    (F : offer) (hf : Mixture wire F (P.eval k)) (he : Fits k F) :
    |score realView F - score fair F| ≤ δ := by
  have : Nonempty sets := IntervalOrder.nonempty k (PositiveSet.plenty k hk)
  simpa only [undo_gap,Finset.expect_const Finset.univ_nonempty] using hu (undo k F)
    (fun _ ↦ NativeShift.shifted_gates k P F hf _) he

end

theorem secure (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (F : Observers) (hf : Small F P) (he : ∀ᶠ i in atTop, Fits i (F i)) :
    DigitSlice.Secure noise F := by
  obtain ⟨δ,hd,hu⟩ := uniform hl (queryPoly P)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hd
    (IntervalTriangle.zero_private hl P F hf))
  filter_upwards [FreeSet.ready,hu,he] with i hk hi h
  apply ENNReal.ofReal_le_ofReal
  let Q := GSWOneCircular.ideal (native i) (dimension i) (publicSamples i)
  exact (abs_sub_le _ (score Q (F i)) _).trans
    (add_le_add (original_bound i hk P hi (F i) (hf i) h) (abs_sub_comm _ _).le)

end FormalProof4FHE.LWE.GSWOneCircular.PanelFamily
