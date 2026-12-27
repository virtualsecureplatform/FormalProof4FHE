import FormalProof4FHE.LWE.GSWOneCircularAdaptiveProjectionHybrid

/-! # A uniform bound for the native truncated decisions in both games -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.AdaptiveProjection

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

/-! ## The two branches with the same rule for accepting reads -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Pub" => publicSamples k
local notation "fix" => observe k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "View" => StoredParity.Circuit.View k
local notation "save" => storeTranscript (native k) (n := N) (p := Pub)
local notation "im" d:arg => BinaryAux.Image k d

local notation "set" => Finset (Fin (dimension k))

local notation "Graph" => Pairs (dimension k)
local notation "SetView" => StoredParity.Circuit.View k → Pairs (dimension k)
local notation "atKey" => NativeMarks.offset k ∅ ∅

variable {r b : ℕ} [NeZero r] [NeZero b]
local notation "X" => Draw r b
variable (e : Fin r × Fin b ↪ Fin (dimension k)) (t : Bits (dimension k))
local notation "pick" i:arg => BlockChoice.support e i
local notation "red" => NativeRecord.limit k
local notation "price" a:arg j:arg d₀:arg => PairRecord.price (dimension k) d₀ a j ((1/2:ℝ)^k)
local notation "s" i:arg => FreshSphere.flip t (BlockChoice.support e i)
local notation "blankMark" => stamp (native k) (publicSamples k) (blank k)

omit [NeZero r] [NeZero b] in
theorem injective : Function.Injective (fun i ↦ s i) := by
  intro x y h
  apply BlockChoice.injective e
  simpa only [FreshSphere.flip_eq] using congrArg (NativeShort.dif t) h

variable {d h c m₀ j w₀ : ℕ} [NeZero h] {D : ViewObserver k}
    {G : StoredParity.Circuit.View k → Pairs (dimension k)}
    (hs : RecordEnergy.Fits k r b c ((dimension k+1)^w₀))
    (hr : h ≤ r) (hh : 2 ≤ h) (hm : 48*r^2 ≤ m₀^2*h) (hb : h+m₀*j ≤ c)

include hs hr hh hm hb

theorem genuine (hg : Records k G D) :
    Model k (fun i ↦ s i) (fun i ↦ red d G (pick i) D)
      (fun i ↦ effect k t (pick i)) w₀ (price m₀ j d) := by
  intro C V
  let key (i : X) := s i
  let tag (i : X) := BinaryAux.code C (key i)
  let F (u : im w₀) (x : Ks) := V u x + atKey t 0
  have hf : RecordEnergy.Fits k r b c (Fintype.card (im w₀)) := by
    rw [BinaryAux.image_card]
    exact hs
  simp only [effect,← add_assoc]
  exact NativeRecord.probe_bound k e t hg key tag F (injective k e t) hf hr hh hm hb

theorem homogeneous :
    Model k (fun i ↦ s i) (fun i ↦ red d G (pick i) D)
      (fun _ ↦ blankMark) w₀ (price m₀ j d) := by
  intro C V
  let key (i : X) := s i
  let tag (i : X) := BinaryAux.code C (key i)
  let F (p : X × Ks) := V (tag p.1) p.2 + blankMark
  let P (p : X × Ks) (_ : Graph) := G (save (F p))
  let B (p : X × Ks) (_ : Graph) := test k D (F p)
  have hf : RecordEnergy.Fits k r b c (Fintype.card (im w₀)) := by
    rw [BinaryAux.image_card]
    exact hs
  have hp : RecordEnergy.Knows tag P := by
    intro i l he z
    simp only [P,F,he]
  have hu : RecordEnergy.Knows tag B := by
    intro i l he z
    simp only [B,F,he]
  have ht (p : X × Ks) (T : Graph) : |B p T| ≤ 1 := by
    unfold B
    rw [test,
      abs_of_nonneg ENNReal.toReal_nonneg,← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  simp_rw [NativeRecord.reading]
  exact RecordEnergy.diagonal e key tag P B (injective k e t) hp hu ht
    (fun _ _ _ _ ↦ ⟨rfl,rfl⟩) hf hr hh hm hb

noncomputable def fee (m₀ j d : ℕ) (ε : ℝ) :=
  FreshEntropy.loss k * (ε + price m₀ j d) + FreshEntropy.loss k * (ε + price m₀ j d)

noncomputable def difference (d : ℕ) (G : SetView) (D : offer) (y : Ks) (U : set) :=
  let O := red d G U D
  fix O y y - fix O y (blank k)

theorem finite {ε : ℝ} (hg : Records k G D)
    (hc : ∀ i, SourceRank.Close k w₀ (red d G (pick i) D) ε) :
    (𝔼 i, |difference k d G D (s i) (pick i)|) ≤ fee k m₀ j d ε := by
  have h₁ := translated_bound k _ _ _ (genuine k e t hs hr hh hm hb hg) hc
  have h₂ := translated_bound k _ _ _ (homogeneous k e t hs hr hh hm hb) hc
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun i _ ↦ ?_
  let O := red d G (pick i) D
  change |fix O (s i) (s i) - fix O (s i) (blank k)| ≤ _
  rw [NativeRecord.real,as_message]
  exact (abs_sub_le _ (score fair O) _).trans (add_le_add le_rfl (abs_sub_comm _ _).le)

end

/-! ## The truncated comparison on a uniform set of positions -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "View" => StoredParity.Circuit.View k

local notation "set" => Finset (Fin (dimension k))

variable {r b : ℕ} [NeZero r] [NeZero b]
variable (e : Fin r × Fin b ↪ Fin (dimension k)) (t : Bits (dimension k))
local notation "pick" i:arg => BlockChoice.support e i
local notation "red" => NativeRecord.limit k

variable {d h c m₀ j w₀ : ℕ} [NeZero h] {D : ViewObserver k}
    {G : StoredParity.Circuit.View k → Pairs (dimension k)}
    (hs : RecordEnergy.Fits k r b c ((dimension k+1)^w₀))
    (hr : h ≤ r) (hh : 2 ≤ h) (hm : 48*r^2 ≤ m₀^2*h) (hb : h+m₀*j ≤ c)

include hs hr hh hm hb

theorem layout {ε : ℝ} (hg : Records k G D)
    (hc : ∀ U : set, SourceRank.Close k w₀ (red d G U D) ε) :
    (𝔼 y, 𝔼 i, |difference k d G D y (pick i)|) ≤ fee k m₀ j d ε := by
  refine le_trans (b := 𝔼 z : Ks, 𝔼 i, |difference k d G D
    (FreshSphere.flip z (pick i)) (pick i)|) ?_ ?_
  · apply le_of_eq
    rw [Finset.expect_comm]
    conv_rhs => rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun i _ ↦ ?_
    symm
    exact Fintype.expect_equiv (Function.Involutive.toPerm
      (fun y : Ks ↦ FreshSphere.flip y (pick i)) (fun y ↦ HiddenPositions.undo _ _)) _ _
      (fun _ ↦ rfl)
  exact Finset.expect_le Finset.univ_nonempty fun z _ ↦
    finite k e z hs hr hh hm hb hg (fun _ ↦ hc _)

theorem uniform {ε : ℝ} (hn : r*b ≤ N) (hg : Records k G D)
    (hc : ∀ U : set, SourceRank.Close k w₀ (red d G U D) ε) :
    (𝔼 y, 𝔼 U ∈ supports N r, |difference k d G D y U|) ≤ fee k m₀ j d ε := by
  let E := BlockChoice.place hn
  simp_rw [UniformMarks.symmetrize (e := E)]
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun σ _ ↦
    layout k (E.trans σ.toEmbedding) hs hr hh hm hb hg hc

end

end FormalProof4FHE.LWE.GSWOneCircular.AdaptiveProjection
