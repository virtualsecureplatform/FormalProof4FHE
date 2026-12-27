import FormalProof4FHE.LWE.GSWOneCircularHiddenDigitsSecurity

/-! # Selecting an undisclosed block independently for each decision -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.BlockCertificates

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open TFHE.NoiseBounds

open StoredParity.Circuit (Circular)
open NativeHints (genuine_body advantage_eq as_message)
open GSWQuadraticPreimage (splitEquiv)
open GSWMixedStoredView
open JointCompression (joint privateAt)
open NativeHints (record adjust body upperPart relevant address Label)
open BoundedMoment
open JointCompression (Close)
open PairBalance (test)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (smaller square_bound)
open NativeHints (penalty)

open NativeDiagonal (probe)
open DigitSlice (layer avg)
open RowColumn (panel rate branch compressed)
open FreshEntropy (atStep before)
open LocalReserve (average total triangle convex selection)

open FreshSphere (flip flip_eq sphere)
open CountTails (balance loss hits radix exponent bits)
open InsideKey (restrict assemble)
open ProjectionTest (Near Private Energy label pooled)

open SparseClique (few supports center encode identity changeGap shift translate)
open HiddenPositions (Choices Enough risk reachNear reachFar)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshSphere (order)

open BlockChoice (countAt cells hint support secret Draw)
open MarkedCells (capacity covers picked hit Pairs)
open SparseFlip (indicator)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (levelRow gadgetBlock signal_product)
open SparseClique (slope direction cross)

open PairRecord (active trim)
open NativeMarks (keep)

open NativeRecord (Records effect put)

open Sketch (accept)
open NativeHints (proxy_body erase_lower)

open NativeBlock (Price Apart)
open AdaptiveOmission (Stable flag)
open IntervalCover.Circuit.Gates.Decode (queryPoly)

open NativeHints (upper_pair upper_public upper_elsewhere internal)
open OmissionTests (Criterion eligible chance)
open ReadGates (work)
open NativeAdaptive (counter)

open HiddenEntries (Affected miss Flags cost Partial)
open IntervalBits (mass frame Covered Idle negative digit bump)
open AdaptiveOmission (unit rate sample)

open OmissionTests (Public compare outside)

/-! ## Averaging lower bounds over a uniform secret and a stored observation -/

section

variable (k : ℕ)
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "View" => StoredParity.Circuit.View k

local notation "Density" => Bits (dimension k) → StoredParity.Circuit.View k → ℝ
local notation "Law" => Bits (dimension k) → ProbComp (StoredParity.Circuit.View k)
local notation "Probe" => Bits (dimension k) → ViewObserver k
local notation "nullLaw" => fun _ : Bits (dimension k) ↦
  GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)

noncomputable def mean (A : Law) (f : Density) := 𝔼 s, expectation (A s) (f s)

noncomputable def hitRate (F : Probe) : Density := fun s v ↦ Pr[= true | F s v].toReal

theorem score_eq (A : Law) (F : Probe) :
    mean k A (hitRate k F) = 𝔼 s, score (A s) (F s) := by
  unfold hitRate
  simp only [mean,Extrapolate.score,PartialSearch.event]

theorem mono (A : Law) {f g : Density} (h : ∀ s x, f s x ≤ g s x) :
    mean k A f ≤ mean k A g := by
  refine Finset.expect_le_expect fun s _ ↦ ?_
  unfold expectation
  exact Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h s x) ENNReal.toReal_nonneg

theorem complement (A : Law) (f : Density) :
    mean k A (fun s x ↦ 1 - f s x) = 1 - mean k A f := by
  simp only [mean,SquaredBias.expectation_sub,expectation_const,Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty]

theorem uniform {f : Density} {η : ℝ} (h : ∀ x, (𝔼 s, f s x) ≤ η) :
    mean k (nullLaw) f ≤ η := by
  refine le_trans ?_ (expectation_const fair η).le
  unfold mean expectation
  rw [Finset.expect_sum_comm]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← Finset.mul_expect]
  exact mul_le_mul_of_nonneg_left (h x) ENNReal.toReal_nonneg

variable {I : Type} [Fintype I]

noncomputable def pool (F : I → Probe) : Density := fun s x ↦ ∑ i, hitRate k (F i) s x

theorem pool_eq (A : Law) (F : I → Probe) :
    mean k A (pool k F) = ∑ i, mean k A (hitRate k (F i)) := by
  unfold mean pool expectation
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro s _
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

end

/-! ## Each contribution is compared using its own undisclosed block -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Pub" => publicSamples k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "fix" => observe k
local notation "adj" => observeBody k
local notation "allBits" => (Finset.univ : Finset (Fin (dimension k)))
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)

local notation "set" => Finset (Fin (dimension k))

local notation "Tape" => ProbComp.sampleIID (count k) (fresh k)

local notation "Probe" => Bits (dimension k) → ViewObserver k
local notation "realLaw" => fun s ↦ translated k s (stamp (native k) (publicSamples k) s)
local notation "nullLaw" => fun _ : Bits (dimension k) ↦
  GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)

def Eligible (F : Probe) (d b : ℕ) :=
  ∃ T : set, d ≤ T.card ∧ Public k T F ∧
    (∀ s, Mixture wire (F s) b) ∧
    (∀ s, HiddenDigits.Sum k T s (test k (F s)))

theorem exact_upper {T : set} {s : Ks} {D : offer}
    (h : HiddenDigits.Sum k T s (test k D)) (v : Y) :
    adj D s (v + upperPart k T s) = adj D s v := by
  rw [AdaptiveOmission.average,AdaptiveOmission.average]
  apply congrArg (expectation Tape)
  funext x
  rw [add_right_comm]
  exact HiddenDigits.sum_cancel k h (v+x)

variable (P : Polynomial ℕ) {d : ℕ} {δ : ℝ}
  (hp : Price k (fresh k) d (Polynomial.eval k (queryPoly P)) 1 δ) (hδ : 0 ≤ δ)

include hp hδ in
theorem piece {F : Probe} (h : Eligible k F d (P.eval k)) :
    |mean k (realLaw) (hitRate k F) - mean k (nullLaw) (hitRate k F)| ≤ penalty k + δ := by
  obtain ⟨T,ht,hf,hg,he⟩ := h
  have hi := OmissionTests.compare k P hp hδ ht F _ hg hf
    (OmissionTests.outside k (Finset.Subset.refl T))
  rw [score_eq,score_eq,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (le_trans ?_ (add_le_add le_rfl hi))
  rw [← Finset.expect_const Finset.univ_nonempty (penalty k) (ι := Ks),
    ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [← as_message]
  have hb := erase_lower k (F s) T s
  rw [exact_upper k (he s)] at hb
  refine (abs_sub_le _ (adj (F s) s (body k T s)) _).trans (add_le_add hb ?_)
  rw [proxy_body]

include hp hδ in
theorem zero (D : offer) (hd : Mixture wire D (P.eval k)) (hdim : d ≤ N) :
    |(𝔼 s : Ks, fix D s (blank k)) - score fair D| ≤ δ := by
  have ht : d ≤ (allBits).card := by simpa using hdim
  rw [← Finset.expect_const Finset.univ_nonempty (score fair D) (ι := Ks),
    ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  simp_rw [as_message]
  exact OmissionTests.compare k P hp hδ ht (fun _ ↦ D)
    (fun _ ↦ stamp (native k) Pub (blank k)) (fun _ ↦ hd) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)

include hp hδ in
theorem lower {I : Type} [Fintype I] {F : I → Probe}
    (h : ∀ i, Eligible k (F i) d (P.eval k)) :
    mean k (nullLaw) (pool k F) - mean k (realLaw) (pool k F) ≤
      (Fintype.card I:ℝ)*(penalty k + δ) := by
  rw [pool_eq,pool_eq,← Finset.sum_sub_distrib,← Finset.card_univ,← nsmul_eq_mul,
    ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  exact (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (piece k P hp hδ (h i)))

end

end FormalProof4FHE.LWE.GSWOneCircular.BlockCertificates
