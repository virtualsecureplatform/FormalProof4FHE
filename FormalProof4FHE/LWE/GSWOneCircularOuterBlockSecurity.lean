import FormalProof4FHE.LWE.GSWOneCircularOuterBlockLift

/-! # Conditional LWE on a prescribed block of the interval key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OuterBlock
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open NativeSpread (SmallCost)
open NativeBlock (Price pad pad_gate pad_real pad_fair)
open NativeResize (liftTest)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Worst.Padding
open OuterLWE (padding)

/-! ## Label choices after revealing the exterior secret -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "q" => modulus k
local notation "W" => width k
local notation "w" => width (FreeSet.index k)
local notation "V" => modulus (FreeSet.index k)
local notation "U" => padding k (FreeSet.index k)
local notation "χ" => noise k
local notation "η" => narrow (FreeSet.index k)
variable {d : ℕ}
local notation "Reader" => BatchTranscript (ZMod (modulus k)) d (count k) → ProbComp Bool
local notation "budget" P:arg => Polynomial.eval k (NativeResize.overhead P)

theorem selected (hd : d ≤ N) (P : Polynomial ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hc : SmallCost V d M w (budget P) η δ)
    {L : Type} [Fintype L] {l : ℕ} (hl : Fintype.card L ≤ l)
    (z : Bits d → L) (F : L → Reader) (hf : ∀ i, Mixture (batch q d M W) (F i) (P.eval k)) :
    (𝔼 s, deviation k (F (z s)) s) ≤ loss k + l * δ := by
  have hb := BlockLWE.labeled η z (fun i ↦ liftTest U χ (F i))
    (fun i ↦ overhead k hd P (hf i)) hc
  refine (Finset.expect_le_expect (s := Finset.univ)
    (fun s _ ↦ compare k hd (F (z s)) s)).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add le_rfl (hb.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hδ))

theorem finite (hd : d ≤ N) (P : Polynomial ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hc : SmallCost V d M w (budget (queryPoly P)) η δ) (l : ℕ) :
    Price k χ d (P.eval k) l (loss k + l * δ) := by
  intro e b L _ hL z F hf
  have hh := selected k hd (queryPoly P) hδ hc hL z (fun i ↦ pad k e b (F i))
    (fun i ↦ pad_gate k e b _ P (hf i))
  refine le_trans (le_of_eq (Finset.expect_congr rfl ?_)) hh
  intro a _
  exact congrArg abs (congrArg₂ (· - ·) (pad_real k χ e b a (F (z a)))
    (pad_fair k e b (F (z a))))

end

theorem priced {D : ℕ → ℕ} (hd : ∀ᶠ i in atTop, D i ≤ dimension i)
    (hl : OuterLWE.Secure FreeSet.index D) : IntervalDepth.Priced D := by
  intro P T
  obtain ⟨δ,hδ,he,hc⟩ := OuterLWE.uniform_cost _ _ hl (NativeResize.overhead (queryPoly P))
  let ε (i : ℕ) := loss i + T.eval i * δ i
  have he' : negligible (fun i ↦ ENNReal.ofReal (ε i)) :=
    negligible_ofReal_add loss_small (scaled T he)
  refine ⟨fun i ↦ max (ε i) 0,by simpa using he',?_⟩
  filter_upwards [hd] with i hi
  refine ⟨le_max_right _ _,?_⟩
  intro e b L hL hv z F hf
  exact (finite i hi P (hδ i) (hc i) (T.eval i) e b L hv z F hf).trans (le_max_left _ _)

theorem regular (hl : OuterLWE.Secure FreeSet.index aux) : IntervalDepth.Priced aux :=
  priced (Eventually.of_forall IntervalTriangle.room) hl

theorem short (hl : OuterLWE.Secure FreeSet.index FixedBlock.left) :
    IntervalDepth.Priced FixedBlock.left :=
  priced (BlockLWE.fits.mono fun i hi ↦ hi.trans (IntervalTriangle.room i)) hl

/-! ## Allowing a polynomial list on the smallest free block -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "J" => FreeSet.index k
local notation "χ" => noise k
local notation "slot" => Finset (Fin (dimension k))
local notation "test" => ViewObserver k
local notation "toll" => IntervalBits.loss k (width (FreeSet.index k))
local notation "readCost" P:arg => Polynomial.eval k (queryPoly (NativeFixedBody.budget P))
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (noise k)

theorem cost (P : Polynomial ℕ) {d l : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hp : Price k χ d (readCost P) l δ)
    (F : test) (hf : NativeTag.OnMasks k F (P.eval k)) (T : slot)
    (ht : d ≤ T.card) (hh : BodyLabels.Few k T l F) :
    (adv) F ≤ toll + (N:ℝ)*δ + (N:ℝ)*δ := by
  have ha (b : Affine.Body k) :
      NativeTag.Local k d l F (BodyLabels.phase k T) (BodyLabels.move k T) b := by
    obtain ⟨T',hU,hu⟩ := BodyLabels.identified k T F hh b
    exact ⟨T',ht.trans hU,hu⟩
  refine (BodyLabels.compare k T F).trans (add_le_add (add_le_add le_rfl
    (IntervalDepth.mean k χ P hp hδ F hf _ _ ha)) ?_)
  exact IntervalDepth.mean k χ P hp hδ F hf _ _ (NativeTag.zero_local k _ _ _ ha)

end

theorem few {D : ℕ → ℕ} (hp : IntervalDepth.Priced D)
    (P J : Polynomial ℕ) (F : Observers)
    (hf : ∀ᶠ i in atTop, NativeTag.OnMasks i (F i) (P.eval i))
    (ht : ∀ᶠ i in atTop, ∃ T, D i ≤ T.card ∧ BodyLabels.Few i T (J.eval i) (F i)) :
    DigitSlice.Secure noise F := by
  obtain ⟨δ,he,hc⟩ := hp (queryPoly (NativeFixedBody.budget P)) J
  have hn : negligible (fun i ↦ ENNReal.ofReal ((dimension i:ℝ)*δ i)) := by
    simpa only [size_eq] using scaled size he
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add (negligible_ofReal_add ActiveProducts.loss_small hn) hn)
  filter_upwards [hf,ht,hc] with i hi h hu
  obtain ⟨T,hs,hT⟩ := h
  exact ENNReal.ofReal_le_ofReal (cost i P hu.1 hu.2 (F i) hi T hs hT)

theorem secure (hl : OuterLWE.Secure FreeSet.index aux)
    (P J : Polynomial ℕ) (F : Observers)
    (hf : ∀ᶠ i in atTop, NativeTag.OnMasks i (F i) (P.eval i))
    (ht : ∀ᶠ i in atTop, ∃ T, aux i ≤ T.card ∧ BodyLabels.Few i T (J.eval i) (F i)) :
    DigitSlice.Secure noise F :=
  few (regular hl) P J F hf ht

end FormalProof4FHE.LWE.GSWOneCircular.OuterBlock
