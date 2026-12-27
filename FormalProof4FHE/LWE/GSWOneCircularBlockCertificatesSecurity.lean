import FormalProof4FHE.LWE.GSWOneCircularBlockCertificatesComparison

/-! # Security from lower bounds accounting for both outcomes on uniform inputs -/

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

/-! ## Lower bounds on both outcomes suffice on a uniform input -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "View" => StoredParity.Circuit.View k

local notation "PriceAt" P:arg d:arg ε:arg =>
  Price k (fresh k) d (Polynomial.eval k (queryPoly P)) 1 ε

local notation "Density" => Bits (dimension k) → StoredParity.Circuit.View k → ℝ
local notation "Law" => Bits (dimension k) → ProbComp (StoredParity.Circuit.View k)
local notation "Probe" => Bits (dimension k) → ViewObserver k
local notation "realLaw" => fun s ↦ translated k s (stamp (native k) (publicSamples k) s)
local notation "nullLaw" => fun _ : Bits (dimension k) ↦
  GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)

theorem arithmetic {x y a b a' b' r η : ℝ}
    (ha : a ≤ x) (hb : b ≤ 1-x) (ha' : a' ≤ y) (hb' : b' ≤ 1-y)
    (hu : 1-a'-b' ≤ η) (h₁ : a'-a ≤ r) (h₂ : b'-b ≤ r) :
    |x-y| ≤ η+r := by
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem pair (A : Law) (f g : Density) :
    mean k A (fun s x ↦ 1 - f s x - g s x) =
      1 - mean k A f - mean k A g := by
  simp only [mean,SquaredBias.expectation_sub,expectation_const,Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty]

/-- Two families of lower bounds, one per outcome. They can use
different blocks and need only account for the mass of an independent
uniform input. -/
def Certificate (D : offer) (d b j : ℕ) (η : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (F G : I → Probe), Fintype.card I ≤ j ∧
    (∀ i, Eligible k (F i) d b) ∧ (∀ i, Eligible k (G i) d b) ∧
    (∀ s x, pool k F s x ≤ Pr[= true | D x].toReal ∧
      pool k G s x ≤ 1 - Pr[= true | D x].toReal) ∧
    mean k (nullLaw) (fun s x ↦ 1 - pool k F s x - pool k G s x) ≤ η

noncomputable def fee (j : ℕ) (δ η : ℝ) := η + (j : ℝ)*(penalty k + δ) + δ

theorem finite (P : Polynomial ℕ) {d j : ℕ} {δ η : ℝ}
    (hp : PriceAt P d δ) (hδ : 0 ≤ δ) (hd : d ≤ N)
    {D : offer} (hD : Mixture wire D (P.eval k)) (hc : Certificate k D d (P.eval k) j η) :
    adv D ≤ fee k j δ η := by
  obtain ⟨I,hI,F,G,hi,hf,hg,hle,hu⟩ := hc
  let f := hitRate k (fun _ ↦ D)
  have hf' (A : Law) : mean k A (pool k F) ≤ mean k A f :=
    mono k A fun s x ↦ (hle s x).1
  have hg' (A : Law) : mean k A (pool k G) ≤ 1 - mean k A f :=
    (mono k A (g := fun s x ↦ 1 - f s x) (fun s x ↦ (hle s x).2)).trans_eq (complement k A f)
  rw [pair] at hu
  have he := arithmetic (hf' (realLaw)) (hg' _) (hf' (nullLaw)) (hg' _) hu
    (lower k P hp hδ hf) (lower k P hp hδ hg)
  unfold f at he
  rw [score_eq,score_eq,Finset.expect_const Finset.univ_nonempty] at he
  have hn : 0 ≤ penalty k := (abs_nonneg _).trans (erase_lower k D ∅ (blank k))
  have hb := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hi) (add_nonneg hn hδ)
  rw [advantage_eq,Finset.expect_sub_distrib]
  refine (abs_sub_le _ (score fair D) _).trans (add_le_add ?_ ?_)
  · simp_rw [as_message]
    exact he.trans (add_le_add le_rfl hb)
  rw [abs_sub_comm]
  exact zero k P hp hδ D hD hd

end

/-! ## Polynomial families of separately priced decisions -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k

local notation "Probe" => Bits (dimension k) → ViewObserver k

theorem increase {D : offer} {d b b' j : ℕ} {η : ℝ}
    (hc : Certificate k D d b j η) (hh : b ≤ b') :
    Certificate k D d b' j η := by
  have grow (F : Probe) (h : Eligible k F d b) : Eligible k F d b' := by
    obtain ⟨T,ht,hu,hg,he⟩ := h
    exact ⟨T,ht,hu,fun s ↦ ReadGates.increase k (hg s) hh,he⟩
  obtain ⟨I,hI,F,G,hi,hf,hg,hle,hu⟩ := hc
  exact ⟨I,hI,F,G,hi,fun i ↦ grow _ (hf i),fun i ↦ grow _ (hg i),hle,hu⟩

end

section

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

theorem decay (J : Polynomial ℕ) {δ η : ℕ → ℝ}
    (hδ : negligible (fun i ↦ ENNReal.ofReal (δ i))) (hη : negligible (fun i ↦ ENNReal.ofReal (η i))) :
    negligible (fun i ↦ ENNReal.ofReal (fee i (J.eval i) (δ i) (η i))) :=
  negligible_ofReal_add (negligible_ofReal_add hη
    (scaled J (negligible_ofReal_add NativeHints.penalty_small hδ))) hδ

theorem uniform_fee (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i) (hl : Hard dims)
    (P B J : Polynomial ℕ) {η : ℕ → ℝ} (hη : negligible (fun i ↦ ENNReal.ofReal (η i))) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ D : ViewObserver i, Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
        Certificate i D (dims (atRoot i)) (B.eval i) (J.eval i) (η i) →
        advantage (native i) (dimension i) (publicSamples i) (fresh i) D ≤ ε i := by
  obtain ⟨δ,hδ,hp⟩ := NativeScale.pricing dims hd hl (queryPoly (P+B)) 1
  refine ⟨_,decay J hδ hη,?_⟩
  filter_upwards [hp,LocalReserve.sizes dims hd] with i hp' hi
  intro D hD hc
  rw [Polynomial.eval_one] at hp'
  refine finite i (P+B) hp'.2 hp'.1 hi (ReadGates.increase i hD ?_) (increase i hc ?_) <;>
    rw [Polynomial.eval_add] <;> omega

theorem security (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i) (hl : Hard dims)
    (P B J : Polynomial ℕ) {η : ℕ → ℝ} (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (D : ∀ i, ViewObserver i) (hD : Small D P)
    (hc : ∀ᶠ i in atTop, Certificate i (D i) (dims (atRoot i)) (B.eval i) (J.eval i) (η i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  obtain ⟨ε,he,hε⟩ := uniform_fee dims hd hl P B J hη
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [hε,hc] with i hi hi'
  exact ENNReal.ofReal_le_ofReal (hi _ (hD i) hi')

end

end FormalProof4FHE.LWE.GSWOneCircular.BlockCertificates
