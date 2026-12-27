import FormalProof4FHE.LWE.GSWOneCircularEndpointGatesFinite
import FormalProof4FHE.LWE.GSWOneCircularReadRateSecurity

/-! # Adaptive response records of order nine for the original GSW key -/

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

/-! ## A linear number of allowed internal reads -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "A" => twoWidths (atRoot k)
local notation "SetView" => StoredParity.Circuit.View k → Pairs (dimension k)

def blocks := 134217728*(k+1)
def gain := 8*(k+1)
def allowed := (k+1)/8
def visits := blocks k - 7*gain k
def cellsPer := (k+1)^3

theorem fits (hk : 67108864 ≤ k) : blocks k * cellsPer k ≤ N := by
  rw [blocks,cellsPer,Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
  have hh := Nat.mul_le_mul_right ((k+1)^4) (show 134217728 ≤ 2*(k+1) by omega)
  linarith only [hh]

theorem records (hk : 67108864 ≤ k) :
    (OmittedSites.short (Finset.univ : Finset (Fin (blocks k))) (2*allowed k)).card ≤
      2^gain k := by
  have ha : 0 < 2*allowed k := by unfold allowed; omega
  have hh : 2*allowed k ≤ (Finset.univ : Finset (Fin (blocks k))).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    unfold blocks allowed
    omega
  refine (OmittedSites.number hh).trans ?_
  rw [Finset.card_univ,Fintype.card_fin]
  refine (OmittedSites.binomial (b := 2^32) ha ?_).trans ?_
  · have ht : 3*(k+1) ≤ 16*(2*allowed k) := by unfold allowed; omega
    unfold blocks
    linarith only [ht]
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold gain allowed; omega)

theorem labels (hk : 67108864 ≤ k) :
    RecordEnergy.Fits (42*gain k) (blocks k) (cellsPer k) (2*allowed k+visits k) ((N+1)^A) := by
  have hp : 1 ≤ k+1 := by omega
  have hn : N+1 ≤ (k+1)^6 := by
    rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq,pow_succ (k+1) 5]
    have := Nat.one_le_pow 5 (k+1) (by omega)
    nlinarith
  have ha := FreshSphere.aux k (by omega)
  have he : 6*A + (3*(2*allowed k+visits k)+1) + 42*(k+1) ≤ 3*blocks k := by
    unfold allowed visits blocks gain
    omega
  have ht : 2^(2*(42*gain k)) ≤ (k+1)^(42*(k+1)) := by
    rw [show 2*(42*gain k) = 16*(42*(k+1)) by unfold gain; ring,pow_mul]
    exact Nat.pow_le_pow_left (by omega) _
  unfold RecordEnergy.Fits cellsPer
  refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hn A)
    (Nat.mul_le_mul le_rfl (by omega : 2 ≤ k+1))) ht).trans ?_
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_succ,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right hp he

def Reads (G : SetView) (D : ViewObserver k) :=
  ∀ x, Sketch.accept (D x) ≠ 0 → 2^58*(G x).card ≤ (k+1)^9

theorem sparse {G : Pairs N} (hh : 2^58*G.card ≤ (k+1)^9) :
    Sparse (blocks k) (allowed k) G := by
  have ha : k+1 ≤ (allowed k+1)*8 := by unfold allowed; omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 8 by decide)
  calc
    _ ≤ 2*G.card*(blocks k)^2*8 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _))
    _ = 2^58*G.card*(k+1)^2 := by unfold blocks; ring
    _ ≤ (k+1)^9*(k+1)^2 := Nat.mul_le_mul_right _ hh
    _ = (k+1)*(k+1)^10 := by ring
    _ ≤ (allowed k+1)*8*(dimension k).choose 2 := Nat.mul_le_mul ha (ReadRate.supply k)
    _ = _ := by ring

end

/-! ## Security of the fresh game for adaptive reads of a ninth power of the scale -/

section

variable (k : ℕ)
local notation "A" => twoWidths (atRoot k)
local notation "SetView" => StoredParity.Circuit.View k → Pairs (dimension k)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

noncomputable def charge (k : ℕ) (ε : ℝ) :=
  (k:ℝ)*fee k (gain k) ε + (1/2:ℝ)^k * 2

theorem negligible_charge {ε : ℕ → ℝ} (he : negligible (fun i ↦ ENNReal.ofReal (ε i))) :
    negligible (fun i ↦ ENNReal.ofReal (charge i (ε i))) := by
  have hs : negligible (fun i ↦ ENNReal.ofReal ((1/2:ℝ)^gain i)) := by
    refine negligible_of_le ?_ DiscreteGaussianTail.half_pow_negligible
    exact fun i ↦ ENNReal.ofReal_le_ofReal
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold gain; omega))
  have h := negligible_ofReal_add he hs
  have ht := scaled rowPolynomial (scaled ((Polynomial.X+1)^2) (negligible_ofReal_add h h))
  have hb : negligible (fun i ↦ ENNReal.ofReal (FreshEntropy.loss i * (ε i + (1/2:ℝ)^gain i))) := by
    refine negligible_of_le ?_ ht
    intro i
    rw [FreshEntropy.loss,rowPolynomial_eval,Polynomial.eval_pow,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one,mul_assoc,mul_assoc,two_mul]
    exact le_rfl
  have hu := negligible_ofReal_add (scaled Polynomial.X (negligible_ofReal_add hb hb))
    (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible
      DiscreteGaussianTail.half_pow_negligible)
  refine negligible_of_le ?_ hu
  intro i
  rw [charge,mul_two,Polynomial.eval_X]
  exact le_rfl

theorem comparison (hk : 67108864 ≤ k) (P B : Polynomial ℕ) {ε : ℝ}
    (hc : Close k A ((ReadGates.budget P B).eval k) ε)
    {D : ViewObserver k} {G : SetView}
    (hd : Mixture (StoredParity.Circuit.wires k) D (P.eval k))
    (hf : ReadGates.Flags k G (B.eval k)) (hr : Records k G D) (ht : Reads k G D) :
    ReadFilter.gap k D ≤ charge k ε := by
  have hg : NeZero (blocks k) := ⟨by unfold blocks; positivity⟩
  have hb : NeZero (cellsPer k) := ⟨by unfold cellsPer; positivity⟩
  have hs : Thin k (blocks k) (allowed k) G D := fun x hx ↦ sparse k (ht x hx)
  exact finite k (labels k hk) (by unfold gain; omega) (by unfold blocks gain; omega)
    (by unfold visits; omega) (records k hk) (fits k hk) hc hf hr hd hs k (ReadGates.bound k P B)

end

theorem uniform_bound (h : Hard twoWidths) (P B : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (G : StoredParity.Circuit.View i → Pairs (dimension i))
        (D : ViewObserver i), Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
        ReadGates.Flags i G (B.eval i) → Records i G D → Reads i G D →
        ReadFilter.gap i D ≤ ε i := by
  obtain ⟨ε,he,hε⟩ := BinaryAux.transfer twoWidths twoWidths_fits h (ReadGates.budget P B)
  refine ⟨_,negligible_charge he,?_⟩
  filter_upwards [hε,eventually_ge_atTop 67108864] with i hi hk
  exact fun _ _ hd hf hr ht ↦ comparison _ hk _ _ hi hd hf hr ht

theorem security (h : Hard twoWidths) (P B : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hd : Small D P) (hr : ∀ᶠ i in atTop,
      ∃ G, ReadGates.Flags i G (B.eval i) ∧ Records i G (D i) ∧ Reads i G (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  obtain ⟨ε,he,hε⟩ := uniform_bound h P B
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [hε,hr] with i hi hi'
  obtain ⟨G,hg,hr,ht⟩ := hi'
  exact ENNReal.ofReal_le_ofReal ((ReadFilter.advantage_le i (D i)).trans
    (hi G (D i) (hd i) hg hr ht))

end FormalProof4FHE.LWE.GSWOneCircular.EndpointGates
