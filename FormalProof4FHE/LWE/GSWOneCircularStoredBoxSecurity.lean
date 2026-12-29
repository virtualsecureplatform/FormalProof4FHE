import FormalProof4FHE.LWE.GSWOneCircularStoredBoxTransport

/-! # A bound in terms of the response to an offset on the original stored key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredBox
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise radiusAt)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux rounds)
open NativeTriangle (cap)

open NativeTriangle (low)
open IntervalTriangle (Table)
open SecretFilter (translated)

open BoxTangent (Draw)
open BoxInteraction (orderAt)
open FirstPair (compiled)
open TapePrivacy (maskMean)

/-! ## Comparing the signed acceptance probabilities -/

section
variable (k : ℕ)
local notation "q" => modulus k
local notation "d" => aux k
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "rad" => radiusAt k
local notation "retry" => retries k
local notation "offer" => ViewObserver k
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "D" => Fin (aux k)
local notation "ix" => Fin (Nat.choose (aux k) 2)
local notation "Obs" => HelperEntropy.Observation k
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)
local notation "wide" => ZMod (modulus (FreeSet.index k))

variable (e : Fin (aux k) ⊕ Fin (dimension k-aux k) ≃ Fin (dimension k))
local notation "ε₀" => IntervalTriangle.cost k
local notation "χ" => narrow (FreeSet.index k)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "C" => NativeTriangle.correction e (native k) (publicSamples k)
  (width k - width (FreeSet.index k)/3) (2^(width k-width (FreeSet.index k)))
local notation "Z" => IntervalOrdinary.correction k
local notation "errs" => ProbComp.sampleIID (Nat.choose (aux k) 2) (narrow (FreeSet.index k))
local notation "anchor" => BoxInteraction.center k

noncomputable def reaction (F : offer) (x : Draw k) :=
  translated k F (0,body k e (BoxTangent.small k x)) - score fair F

theorem at_center (F : offer) :
    reaction k e F anchor = score realView F - score fair F := by
  have hz : BoxTangent.small k anchor = 0 := by
    funext i
    simp [BoxTangent.small,BoxInteraction.center]
  rw [reaction,hz,zero,show ((0,0):Obs) = 0 from rfl,SecretFilter.plain]

theorem real_mean (he : B ≤ v) (F : offer) (x : Draw k) :
    |(𝔼 s, expectation errs fun f ↦ maskMean s (BoxTangent.shifted k 0 s f x) (compiled k e F)) -
      translated k F (0,body k e (BoxTangent.small k x))| ≤ ε₀ := by
  let z := BoxTangent.small k x
  let G := NativeShift.shifted k F (0,body k e z)
  have hc := FirstPair.close k e he G
  change |score (PackedTriangle.source χ Z) (compiled k e G) - _| ≤ ε₀ at hc
  simp only [FirstParity.marginal,TapePrivacy.score_eq,maskMean] at hc
  have eq (s : Bits d) (f : Ys) (A : Matrix D ix wide) :
      FirstMask.draw s (BoxTangent.shifted k 0 s f x) A =
        FirstMask.draw s (f+Z s) A + change k z := by
    simp [FirstMask.draw,change,z,BoxTangent.shifted,add_assoc]
  simp only [maskMean,eq,transport]
  exact hc

theorem uniform_mean (F : offer) :
    |score ($ᵗ Table k) (compiled k e F) - score fair F| ≤ ε₀ := by
  unfold score
  rw [← probOutput_congr rfl (Core.uniform_law e g pub F)]
  refine (NativeTriangle.uniform (IntervalTriangle.small_split k) (IntervalTriangle.large_split k)
    (UniformInterval.sample q rad retry) C (Restriction.reduce e g pub F)).trans ?_
  exact le_add_of_nonneg_left
    (by unfold NativeTriangle.realCost Reduction.loss Recycle.cost; positivity)

theorem compare (he : B ≤ v) (F : offer) (x : Draw k) :
    |reaction k e F x - BoxInteraction.response k (compiled k e F) x| ≤ ε₀ + ε₀ := by
  rw [abs_sub_comm,BoxInteraction.response,reaction,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (real_mean k e he F x) (uniform_mean k e F))

end

/-! ## Testing low-order dependence on the stored responses -/

section
open BoxInteraction (center orderAt Local lower)
local notation "regular" => OuterLWE.Secure FreeSet.index aux
local notation "E" i:arg => Fin (aux i) ⊕ Fin (dimension i-aux i) ≃ Fin (dimension i)
local notation "S" i:arg => StoredParity.Circuit.wires i
local notation "charge" i:arg => IntervalTriangle.cost i
local notation "cap" b:arg => ((Polynomial.X+1)^(2*b+1) : Polynomial ℕ)
local notation "adv" i:arg => advantage (native i) (dimension i) (publicSamples i) (noise i)

theorem typical (hl : regular) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ᶠ i in atTop, 0 ≤ δ i ∧ ∀ (e : E i) (F : ViewObserver i), Mixture (S i) F (P.eval i) →
        (𝔼 x, |reaction i e F x|) ≤ δ i := by
  obtain ⟨δ,hd,hp⟩ := BoxTangent.secure hl (NativeTriangle.budget P)
  have hc := IntervalTriangle.small_cost
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add hc hc) hd,?_⟩
  filter_upwards [hp,IntervalTriangle.enough] with i hi he
  have hn := FirstPair.cost_nn i
  refine ⟨add_nonneg (add_nonneg hn hn) hi.1,fun e F hf ↦ ?_⟩
  have ht := (BoxInteraction.typical i _).trans (hi.2 0 _ (FirstPair.efficient i e P F hf))
  refine le_trans ?_ (add_le_add le_rfl ht)
  rw [← Finset.expect_const (ι := Draw i) Finset.univ_nonempty (charge i + charge i),
    ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun x _ ↦ ?_
  exact sub_le_iff_le_add.mp ((le_abs_self _).trans
    ((abs_abs_sub_abs_le _ _).trans (compare i e he F x)))

theorem center_gap (i : ℕ) (e : E i) (F : ViewObserver i) :
    abs ((adv i) F - |reaction i e F (center i)|) ≤ IntervalTriangle.baseline i F := by
  rw [at_center]
  unfold advantage IntervalTriangle.baseline score
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left,abs_sub_comm]

noncomputable def residual (i b : ℕ) (e : E i) (F : ViewObserver i) :=
  |reaction i e F (center i) - lower (orderAt b i) (center i) (reaction i e F)|

theorem estimate (i b : ℕ) (hr : 1 ≤ rounds i) (e : E i) (F : ViewObserver i) :
    |(adv i) F - residual i b e F| ≤ IntervalTriangle.baseline i F +
      (((cap b).eval i:ℕ):ℝ) * (𝔼 x, |reaction i e F x|) := by
  refine (abs_sub_le _ |reaction i e F (center i)| _).trans (add_le_add (center_gap i e F) ?_)
  unfold residual
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_cancel]
  exact (BoxInteraction.estimate _ _ _).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (BoxInteraction.affordable i b hr))
      (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _))

theorem comparison (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (b : ℕ) (e : ∀ i, E i) :
    DigitSlice.Secure noise F ↔
      negligible (fun i ↦ ENNReal.ofReal (residual i b (e i) (F i))) := by
  obtain ⟨δ,hd,hp⟩ := typical hl P
  refine ActiveSet.negligible_iff
    (negligible_ofReal_add (IntervalTriangle.zero_private hl P F hf) (scaled (cap b) hd)) ?_
  filter_upwards [hp,FreeSet.growing.eventually (eventually_ge_atTop 1)] with i hi hr
  exact (estimate i b hr _ _).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (hi.2 _ _ (hf i)) (Nat.cast_nonneg _)))

theorem stored (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (b : ℕ) (hv : ∀ᶠ i in atTop, ∃ e : E i, Local (orderAt b i) (reaction i e (F i))) :
    DigitSlice.Secure noise F := by
  obtain ⟨δ,hd,hp⟩ := typical hl P
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add (IntervalTriangle.zero_private hl P F hf) (scaled (cap b) hd))
  filter_upwards [hv,hp,FreeSet.growing.eventually (eventually_ge_atTop 1)] with i hv hi hr
  obtain ⟨e,he⟩ := hv
  have h := (estimate i b hr e (F i)).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (hi.2 _ _ (hf i)) (Nat.cast_nonneg _)))
  rw [residual,BoxInteraction.recover _ he,sub_self,abs_zero,sub_zero] at h
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans h)

end

end FormalProof4FHE.LWE.GSWOneCircular.StoredBox
