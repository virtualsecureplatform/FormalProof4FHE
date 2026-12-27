import FormalProof4FHE.LWE.GSWOneCircularEndpointRecordEnergy
import FormalProof4FHE.LWE.GSWOneCircularReadGatesFinite

/-! # The native GSW comparison by sets of active endpoints -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.EndpointGates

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

open Tangent.Clique.Direct.Reorder.Block
open Sketch (accept)
open AdaptiveProjection (difference)

open ReadFilter (Thin rest Pass Sparse)
open NativeAdaptive (counter)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (adder)

open AdaptiveProjection (Model translated_bound)
open ReadGates (work Flags)

/-! ## Projecting the full key with an endpoint record -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Pub" => publicSamples k
local notation "fix" => observe k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "obs" => HelperEntropy.Observation k
local notation "View" => StoredParity.Circuit.View k
local notation "save" => storeTranscript (native k) (n := N) (p := Pub)
local notation "im" d:arg => BinaryAux.Image k d

local notation "Graph" => Pairs (dimension k)
local notation "atKey" => NativeMarks.offset k ∅ ∅
variable {r b : ℕ} [NeZero r] [NeZero b]
local notation "X" => Draw r b
variable (e : Fin r × Fin b ↪ Fin (dimension k)) (t : Bits (dimension k))
local notation "pick" i:arg => BlockChoice.support e i
local notation "red" => NativeRecord.limit k
local notation "s" i:arg => FreshSphere.flip t (BlockChoice.support e i)
local notation "blankMark" => stamp (native k) (publicSamples k) (blank k)

variable {d c a w₀ : ℕ} {D : ViewObserver k}
    {G : StoredParity.Circuit.View k → Pairs (dimension k)}
    (hs : RecordEnergy.Fits (42*a) r b (2*d+c) ((dimension k+1)^w₀))
    (ha : 0 < a) (hr : 16777216*a ≤ r) (hc : r ≤ c+7*a)
    (hn : (OmittedSites.short (Finset.univ : Finset (Fin r)) (2*d)).card ≤ 2^a)

include hs ha hr hc hn

theorem projected (Z : Graph → obs)
    (hz : ∀ Y : obs, PairRecord.Stable
      (fun T ↦ G (save (Y + Z T))) (fun T ↦ test k D (Y + Z T))) :
    Model k (fun i ↦ s i) (fun i ↦ red d G (pick i) D)
      (fun i ↦ Z (active (pick i))) w₀ ((1/2:ℝ)^a) := by
  intro C V
  let key (i : X) := s i
  let tag (i : X) := BinaryAux.code C (key i)
  let F (p : X × Ks) (T : Graph) := V (tag p.1) p.2 + Z T
  let P (p : X × Ks) (T : Graph) := G (save (F p T))
  let B (p : X × Ks) (T : Graph) := test k D (F p T)
  have hf : RecordEnergy.Fits (42*a) r b (2*d+c) (Fintype.card (im w₀)) := by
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
    rw [test,abs_of_nonneg ENNReal.toReal_nonneg,← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  simp_rw [NativeRecord.reading]
  exact EndpointRecord.diagonal e key tag P B (AdaptiveProjection.injective k e t) hp hu ht
    (fun p ↦ hz (V (tag p.1) p.2)) hf ha hr hc hn

theorem genuine (hg : Records k G D) :
    Model k (fun i ↦ s i) (fun i ↦ red d G (pick i) D)
      (fun i ↦ effect k t (pick i)) w₀ ((1/2:ℝ)^a) := by
  refine projected k e t hs ha hr hc hn
    (fun T ↦ atKey t 0 + (0,NativeRecord.delta k t T)) fun Y ↦ ?_
  simp only [← add_assoc]
  exact NativeRecord.stable k hg (Y + atKey t 0) t

noncomputable def fee (i : ℕ) (ε : ℝ) :=
  FreshEntropy.loss k * (ε + (1/2:ℝ)^i) + FreshEntropy.loss k * (ε + (1/2:ℝ)^i)

theorem block {ε : ℝ} (hg : Records k G D)
    (hp : ∀ i, SourceRank.Close k w₀ (red d G (pick i) D) ε) :
    (𝔼 i, |difference k d G D (s i) (pick i)|) ≤ fee k a ε := by
  have h₁ := translated_bound k _ _ _ (genuine k e t hs ha hr hc hn hg) hp
  have h₂ := translated_bound k _ _ _ (projected k e t hs ha hr hc hn
    (fun _ ↦ blankMark) (fun _ _ _ _ ↦ ⟨rfl,rfl⟩)) hp
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun i _ ↦ ?_
  let O := red d G (pick i) D
  change |fix O (s i) (s i) - fix O (s i) (blank k)| ≤ _
  rw [NativeRecord.real,as_message]
  exact (abs_sub_le _ (score fair O) _).trans (add_le_add le_rfl (abs_sub_comm _ _).le)

end

/-! ## Removing the internal cutoff for arbitrary circuit mixtures -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "wire" => StoredParity.Circuit.wires k
local notation "View" => StoredParity.Circuit.View k

local notation "set" => Finset (Fin (dimension k))

variable {r b : ℕ} [NeZero r] [NeZero b]
variable (e : Fin r × Fin b ↪ Fin (dimension k)) (t : Bits (dimension k))
local notation "pick" i:arg => BlockChoice.support e i
local notation "red" => NativeRecord.limit k

variable {d c a w₀ : ℕ} {D : ViewObserver k}
    {G : StoredParity.Circuit.View k → Pairs (dimension k)}
    (hs : RecordEnergy.Fits (42*a) r b (2*d+c) ((dimension k+1)^w₀))
    (ha : 0 < a) (hr : 16777216*a ≤ r) (hc : r ≤ c+7*a)
    (hn : (OmittedSites.short (Finset.univ : Finset (Fin r)) (2*d)).card ≤ 2^a)

include hs ha hr hc hn

theorem layout {ε : ℝ} (hg : Records k G D)
    (he : ∀ U : set, SourceRank.Close k w₀ (red d G U D) ε) :
    (𝔼 y, 𝔼 i, |difference k d G D y (pick i)|) ≤ fee k a ε := by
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
    block k e z hs ha hr hc hn hg (fun _ ↦ he _)

theorem uniform {ε : ℝ} (hl : r*b ≤ N) (hg : Records k G D)
    (he : ∀ U : set, SourceRank.Close k w₀ (red d G U D) ε) :
    (𝔼 y, 𝔼 U ∈ supports N r, |difference k d G D y U|) ≤ fee k a ε := by
  let E := BlockChoice.place hl
  simp_rw [UniformMarks.symmetrize (e := E)]
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun σ _ ↦
    layout k (E.trans σ.toEmbedding) hs ha hr hc hn hg he

variable {p g z : ℕ} {ε : ℝ} (hl : r*b ≤ dimension k) (hp : Close k w₀ g ε)
    (hf : Flags k G z)

include hl hp hf

theorem pass (hg : Records k G D) (hd : Mixture wire D p)
    (u : ℕ) (hu : p + u * work k z ≤ g) :
    Pass k r d G (fee k a ε) u D := by
  induction u generalizing D p with
  | zero => exact True.intro
  | succ i ih =>
    rw [Nat.succ_mul] at hu
    rw [Pass]
    refine ⟨uniform k hs ha hr hc hn hl hg ?_,?_⟩
    · intro U
      exact hp _ (ReadGates.increase k (ReadGates.limit k d U hf hd) (by omega))
    intro U
    exact ih (ReadFilter.recorded k d G hg U) (ReadGates.remainder k d U hf hd) (by omega)

theorem finite (hg : Records k G D) (hd : Mixture wire D p) (ht : Thin k r d G D)
    (u : ℕ) (hu : p + u * work k z ≤ g) :
    ReadFilter.gap k D ≤ (u:ℝ)*fee k a ε + (1/2:ℝ)^u * 2 :=
  ReadFilter.restore k r d G (by omega) ((Nat.le_mul_of_pos_right _ (NeZero.pos b)).trans hl)
    u D ht (pass k hs ha hr hc hn hl hp hf hg hd u hu)

end

end FormalProof4FHE.LWE.GSWOneCircular.EndpointGates
