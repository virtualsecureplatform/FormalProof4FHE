import FormalProof4FHE.LWE.GSWOneCircularStoredPadGame

/-! # An independent pad and the full stored comparison -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredPad
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open ActiveSet (Full)
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux)

open LabeledProjection (Simulates)

open NativeXor (Fits)

open NativeFlip (retryCost)

open Tangent.Clique.Direct

/-! ## Using side information about a fixed genuine message in a fresh key -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "d" => aux k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "Ks" => Bits (dimension k)
local notation "fee" => IntervalFifteen.price k
local notation "β" => (1/2:ℝ)^width (FreeSet.index k)
local notation "Joint" => Finset (Fin (dimension k)) → ViewObserver k

variable {J : Type} [Fintype J]

def Allows (l : ℕ) := BodyLabels.Room k N l

theorem allowance {a l : ℕ} (ha : a + BodyLabels.reserve k ≤ N) (hl : l ≤ 2^a) :
    Allows k l := by
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hl)).trans (BodyLabels.room k le_rfl ha)

theorem energy (h : Allows k (Fintype.card J)) (t : Ks → J) :
    ProjectionTest.Energy k id t d β := by
  apply BodyLabels.energy k (r := N) t (fun _ ↦ Finset.univ) (fun _ _ ↦ false)
  · simp
  · simp
  exact h

noncomputable def error (D : offer) (s x : Ks) := |atKey k D s x - score fair D|

theorem point (h : Allows k (Fintype.card J)) (t : Ks → J) (x : J → Ks)
    (F : J → offer) {ε : ℝ} (hc : ∀ j, Simulates k (F j) ε) :
    (𝔼 s, error k (F (t s)) s (x (t s))) ≤ fee ε := by
  simp only [error,translated]
  exact LabeledProjection.translated_bound k _ _ (energy k h t) F hc (fun j ↦ stamp g pub (x j))

theorem simple (hi : BodyLabels.reserve k ≤ N)
    (F : offer) {ε : ℝ} (hc : Simulates k F ε) (x : Ks) :
    (𝔼 s, error k F s x) ≤ fee ε :=
  point k (J := Unit) (allowance k (a := 0) (by simpa only [zero_add] using hi) (by simp))
    (fun _ ↦ ()) (fun _ ↦ x) (fun _ ↦ F) (fun _ ↦ hc)

theorem blind_bound (hi : BodyLabels.reserve k ≤ N) (D : Joint)
    {ε : ℝ} (hc : ∀ T, Simulates k (D T) ε) : bias k D ≤ fee ε := by
  rw [bias,blind,uniform,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun T _ ↦ ?_)
  conv_lhs => rhs; rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty (score fair (D T))]
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun x _ ↦ ?_)
  conv_lhs => rhs; rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty (score fair (D T))]
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (simple k hi _ (hc T) x)

end

/-! ## Comparing the pad game and the original stored advantage -/

section
variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (noise k)
local notation "Joint" => Finset (Fin (dimension k)) → ViewObserver k
local notation "zeroView" => GSWOneCircular.zero (native k) (dimension k) (publicSamples k) (noise k)

theorem compare (F : offer) :
    |adv F - gap k (read k F)| ≤
      retryCost k + (IntervalTriangle.baseline k F + bias k (read k F)) := by
  have ha : adv F = |score realView F - score zeroView F| := rfl
  rw [ha,gap]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans (add_le_add (installed k F) ?_)
  rw [bias,reference]
  exact (abs_sub_le _ (score fair F) _).trans (add_le_add le_rfl (abs_sub_comm _ _).le)

noncomputable def centered (F : offer) := |score realView F - score fair F|

theorem genuine (F : offer) : centered k F ≤ adv F + IntervalTriangle.baseline k F :=
  abs_sub_le _ (score zeroView F) _

theorem max (D : Joint) : ∃ T,
    gap k D ≤ (adv (read k (D T) T) + IntervalTriangle.baseline k (read k (D T) T)) +
      retryCost k + bias k D := by
  obtain ⟨A,_,ha⟩ := Finset.exists_max_image Finset.univ
    (fun T ↦ centered k (read k (D T) T)) Finset.univ_nonempty
  refine ⟨A,(abs_sub_le _ (uniform k D) _).trans (add_le_add ?_ (abs_sub_comm _ _).le)⟩
  rw [real,uniform,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun T hT ↦ ?_)
  rw [add_comm]
  refine (abs_sub_le _ (score realView (read k (D T) T)) _).trans (add_le_add
    ((abs_sub_comm _ _).le.trans (transfer k T (D T))) ?_)
  have he : score fair (read k (D T) T) = score fair (D T) := NativeFlip.ideal_apply _ _ _
  rw [← he]
  exact (ha T hT).trans (genuine k _)

end

/-! ## Equivalence of the stored game and a public binary pad on the message vector -/

section
local notation "regular" => OuterLWE.Secure FreeSet.index aux

abbrev Tests := ∀ i, Finset (Fin (dimension i)) → ViewObserver i

def Admissible (P : Polynomial ℕ) (D : Tests) := ∀ i, Fits i (D i) (P.eval i)

def Near (D : Tests) := negligible (fun i ↦ ENNReal.ofReal (gap i (D i)))

def Private := ∀ (P : Polynomial ℕ) (D : Tests), Admissible P D → Near D

theorem baseline (hl : regular) (P : Polynomial ℕ) (D : Tests) (hd : Admissible P D) :
    negligible (fun i ↦ ENNReal.ofReal (bias i (D i))) := by
  obtain ⟨ε,hn,hc⟩ := LabeledProjection.family hl P
  refine negligible_of_eventuallyLE ?_ (IntervalFifteen.price_small hn)
  filter_upwards [BodyLabels.fits_eventually] with i hi
  exact ENNReal.ofReal_le_ofReal (blind_bound i hi _ (fun T ↦ hc i _ (hd i T)))

theorem compiled (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    DigitSlice.Secure noise F ↔ Near (fun i ↦ read i (F i)) := by
  have hb := baseline hl (NativeFlip.cost P) (fun i ↦ read i (F i)) (fun i ↦ build i P (hf i))
  refine ActiveSet.negligible_iff (negligible_ofReal_add NativeFlip.retry_small
    (negligible_ofReal_add (IntervalTriangle.zero_private hl P F hf) hb)) ?_
  exact Eventually.of_forall fun i ↦ compare i _

theorem full_iff (hl : regular) : Full ↔ Private := by
  constructor
  · intro hs P D hd
    choose A hA using fun i ↦ max i (D i)
    let F : Observers := fun i ↦ read i (D i (A i)) (A i)
    have hf : Small F (NativeFlip.cost P) := fun i ↦ build i P (hd i (A i)) (A i)
    have hn := hs _ F hf
    unfold DigitSlice.Secure at hn
    refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (hA i)) ?_
    exact negligible_ofReal_add (negligible_ofReal_add
      (negligible_ofReal_add hn (IntervalTriangle.zero_private hl _ F hf))
      NativeFlip.retry_small) (baseline hl P D hd)
  intro hs P F hf
  exact (compiled hl P F hf).mpr (hs (NativeFlip.cost P) _ fun i ↦ build i P (hf i))

theorem family (hl : regular) (h : Private) : Operational.Reusable noise ∧ Full :=
  ⟨Operational.interval_correct,(full_iff hl).mpr h⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.StoredPad
