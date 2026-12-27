import FormalProof4FHE.LWE.GSWOneCircularFreshBlockMeanShifts

/-! # One comparison for every block and response offset -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.FreshBlockMean
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open NativeBias (iid_average uniform_average)
open NativeShort (price project mat)
open HelperEntropy (exchange)
open NativeExtend (medium)
open NativeSpread (fixed uniform start risk branch output simulate shifted embed SmallCost)
open NativeResize (widen merge discrepancy)
open TFHE.NoiseBounds
open HelperEntropy (padding modulus_split high)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix
  (atRoot smaller square_bound poly_mono index_negligible)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open IntervalDepth (idx below keep budget budget_le split_modulus)
open IntervalCover (radiusAt)
open NativeLift (work cap cap_small mean_charge)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open IntervalCover (noise)
open Restriction (join masks Masks joined)
open IntervalLift (first second toll fee)
open LocalInterval (Partition block expand AffineOn Priced)
open ParityGrid (Place Layout encode model turn belongs)
open NativeParity (offset)
open IntervalDepth (observe)
open NativeHints (address address_pair address_body address_public)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open IntervalBits (high low band)
open LocalLevels (Active Internal Affected delta proxy change gap Paid Valid)
open IntervalBits (mass frame bitAt)
open DigitSlice (coefficient bill)
open WindowMask (SmallMean)

open NativeHints (upperPart lowerPart adjust record body observeBody)
open NativeBlock (Price Apart Consistent Few shortfall)
open PrecisionGates (twoWidths twoWidths_fits)

/-! ## Ordinary LWE bounds the signal outside the block with arbitrary offsets -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "pub" => publicSamples k
local notation "χ" => fresh k
local notation "adj" => IntervalDepth.observe k (fresh k)

local notation "z" => (2 : ZMod (modulus k))

local notation "Raw" => HelperEntropy.Observation k

local notation "iid" => GSWOneCircular.ideal (native k) N pub
local notation "row" => publicColumn (native k) (n := N) (p := pub)

variable {d : ℕ} {ε : ℝ} (P : Polynomial ℕ)
  (hp : NativeBlock.Price k (fresh k) d ((queryPoly P).eval k) 1 ε)
  (hε : 0 ≤ ε) (D : ViewObserver k)
  (hd : Mixture (StoredParity.Circuit.wires k) D (P.eval k))
  (T : Finset (Fin (dimension k))) (ht : d ≤ T.card)
include hp hε hd ht

theorem affine (A : Ks → Mask) (ha : ∀ s t, Apart T s t → A t = A s) (v : Y) :
    (𝔼 s, |adj D s (binaryEmbed s ᵥ* A s + v) - score iid D|) ≤ ε := by
  let z' (s : Ks) : Raw := (-(A s),v)
  let F (s : Ks) := NativeResize.query k D (z' s)
  have hf (s : Ks) : Few k F T s 1 := by
    refine ⟨{NativeBlock.row k (F s)},by simp,?_⟩
    intro t he
    simp only [F,z',ha s t he,Finset.mem_singleton]
  have he := NativeBlock.priced k χ hp hε F
    (fun s ↦ NativeResize.query_gate k D P hd _) (fun _ ↦ T) (fun _ _ _ ↦ rfl) hf
  simpa only [NativeBlock.loss,F,z',IntervalDepth.translate,NativeResize.query_fair,
    shortfall,ite_eq_right (not_lt.mpr ht),Finset.expect_const Finset.univ_nonempty,
    add_zero] using he

theorem zero : (𝔼 s, |adj D s 0 - score iid D|) ≤ ε := by
  simpa only [vecMul_zero,add_zero] using
    affine k P hp hε D hd T ht (fun _ ↦ 0) (fun _ _ _ ↦ rfl) 0

theorem translated (v : Y) :
    (𝔼 s, |adj D s (body k T s + v) - score iid D|) ≤ ε := by
  let A (s : Ks) := (Worst.PublicRelation.Lifted.gadgetBlock k *
    NativeHints.linear k T (record k T s)).transpose
  have ha (s t : Ks) (h : Apart T s t) : A t = A s := by
    have he : record k T t = record k T s := by
      funext i
      exact h _ (Finset.mem_compl.mp i.property)
    unfold A
    rw [he]
  have hb (s : Ks) : body k T s = binaryEmbed s ᵥ* A s := by
    unfold A
    rw [vecMul_transpose,NativeHints.body,NativeHints.proxy,mulVec_mulVec]
  simp only [hb]
  exact affine k P hp hε D hd T ht A ha v

theorem outside (v : Y) :
    (𝔼 s, |adj D s (body k T s + v) - adj D s 0|) ≤ ε + ε := by
  refine (Finset.expect_le_expect (fun s _ ↦ abs_sub_le _ (score iid D) _)).trans ?_
  rw [Finset.expect_add_distrib]
  refine add_le_add (translated k P hp hε D hd T ht v) ?_
  simp only [abs_sub_comm (score iid D)]
  exact zero k P hp hε D hd T ht

end

/-! ## A single comparison for every extra response offset -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Y" => Correction.Affine.Body k
local notation "O" => ViewObserver k
local notation "SetK" => Finset (Fin (dimension k))
local notation "adj" => IntervalDepth.observe k (fresh k)

local notation "Table" => Fin (dimension k) × Fin (dimension k) → ZMod (modulus k)
local notation "pen" => NativeHints.penalty k

theorem penalty_nonneg : 0 ≤ pen :=
  (abs_nonneg _).trans (discard k (fun _ ↦ pure true) ∅ (fun _ ↦ false) 0)

theorem point (D : O) (T : SetK) (s : Ks) (v : Y) :
    |𝔼 b, test k D s (v + shift k T b)| ≤
      pen + 𝔼 b, |adj D s (body k T s + (v + shift k T b)) - adj D s 0| := by
  let t (b : Table) := adj D s (body k T s + (v + shift k T b)) - adj D s 0
  have he : |(𝔼 b, test k D s (v + shift k T b)) - 𝔼 b, t b| ≤ pen := by
    simp only [test,t,Finset.expect_sub_distrib,sub_sub_sub_cancel_right]
    rw [← absorb,← Finset.expect_sub_distrib]
    exact (Finset.abs_expect_le _ _).trans
      (Finset.expect_le Finset.univ_nonempty fun b _ ↦ discard k D T s _)
  exact (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ (𝔼 b, t b))).trans
    (add_le_add he (Finset.abs_expect_le _ _))

end

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k

local notation "pen" => NativeHints.penalty k

variable {d : ℕ} {ε : ℝ} (P : Polynomial ℕ)
  (hp : NativeBlock.Price k (fresh k) d ((queryPoly P).eval k) 1 ε)
  (hε : 0 ≤ ε) (D : ViewObserver k)
  (hd : Mixture (StoredParity.Circuit.wires k) D (P.eval k))
  (T : Finset (Fin (dimension k))) (ht : d ≤ T.card)
include hp hε hd ht

theorem conditional (v : Y) :
    (𝔼 s, |𝔼 b, test k D s (v + shift k T b)|) ≤ pen + (ε + ε) := by
  refine (Finset.expect_le_expect (fun s _ ↦ point k D T s v)).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,Finset.expect_comm]
  exact add_le_add le_rfl (Finset.expect_le Finset.univ_nonempty
    fun b _ ↦ outside k P hp hε D hd T ht (v + shift k T b))

theorem finite (v : Y) :
    |RareShift.step (shift k T) (profile k D) v| ≤ pen + (ε + ε) := by
  unfold RareShift.step profile
  rw [Finset.expect_comm]
  exact (Finset.abs_expect_le _ _).trans (conditional k P hp hε D hd T ht v)

end

/-! ## Uniform block averaging under ordinary binary-secret LWE -/

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k
local notation "O" => ViewObserver k
local notation "SetK" => Finset (Fin (dimension k))

local notation "Table" => Fin (dimension k) × Fin (dimension k) → ZMod (modulus k)

def Bounded (D : O) (m : ℕ) (ε : ℝ) :=
  ∀ T : SetK, m ≤ T.card → ∀ v, |RareShift.step (shift k T) (profile k D) v| ≤ ε

variable {I : Type} [Fintype I] [Nonempty I] (T : I → Finset (Fin (dimension k)))

noncomputable def move (u : I × Table) : Y := shift k (T u.1) u.2

theorem mixture {D : O} {m : ℕ} {ε : ℝ} (he : Bounded k D m ε) (ht : ∀ i, m ≤ (T i).card)
    (v : Y) : |RareShift.step (move k T) (profile k D) v| ≤ ε := by
  unfold RareShift.step move
  rw [← Finset.univ_product_univ,Finset.expect_product]
  exact (Finset.abs_expect_le _ _).trans
    (Finset.expect_le Finset.univ_nonempty fun i _ ↦ he _ (ht i) v)

end

section

theorem uniform (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, 0 ≤ ε i ∧ ∀ D : ViewObserver i,
        Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
          Bounded i D (d (atRoot i)) (ε i) := by
  obtain ⟨ε,he,ht⟩ := NativeScale.pricing d hd hl (queryPoly P) 1
  refine ⟨_,negligible_ofReal_add NativeHints.penalty_small (negligible_ofReal_add he he),?_⟩
  filter_upwards [ht] with i hi
  rw [Polynomial.eval_one] at hi
  exact ⟨add_nonneg (penalty_nonneg i) (add_nonneg hi.1 hi.1),
    fun D hu T hh ↦ finite i P hi.2 hi.1 D hu T hh⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.FreshBlockMean
