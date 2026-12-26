import FormalProof4FHE.LWE.GSWOneCircularMaskCoinsReader

/-! # Security with all responses and a linear number of hidden mask bits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskCoins
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open NativePublic (run)
open NativeParity (accept)
open Tangent.Clique.Direct
open ControlSlots (Single slopes affine)

/-! ## An advantage bound on the original ordered key -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index levelRow signal_product at_level at_public product)
variable (k : ℕ) {b l u : ℕ} {δ : ℝ}
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "idealView" => GSWOneCircular.ideal (native k) N pub
local notation "fee" => (1/2:ℝ)^k
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "Pool" => Fin l ↪ Fin (dimension k)

local notation "Entry" => Fin (dimension k)

open NativePublic (rowMask row_phase)
local notation "Marks" => Fin l ↪ Fin (count k)

open ControlRequests (loss)

theorem bound (P : Polynomial ℕ)
    (ha : RowSwap.Price k u ((queryPoly (queryPoly P)).eval k) b δ)
    (hδ : 0 ≤ δ) (L : Pool) (hl : 3*(u+k) ≤ l) (p : Entry) (hp : p ∉ Set.range L)
    (J : Marks) (D : offer) (hd : Mixture S D (P.eval k)) (hc : Codes k L p J b D) :
    NativeProtocol.realGap k D ≤ δ + fee := by
  obtain ⟨z,w,hw⟩ := reduce k L p hp J D hc
  have ht : NativeProtocol.realGap k D ≤ 𝔼 s, loss k D s := by
    unfold NativeProtocol.realGap
    rw [Complement.real_score,← Finset.expect_const
      (Finset.univ_nonempty (α := Ks)) (score idealView D),← Finset.expect_sub_distrib]
    simp only [loss,observe_mark]
    exact Finset.abs_expect_le _ _
  refine ht.trans (le_trans ?_ (finite k ha hδ L hl _ _ (short k P D hd L p hp J z w)))
  apply Finset.expect_le_expect
  intro s _
  rw [loss,← real k L p hp J D _ hw,← ideal k L p hp J D _ hw s,← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

/-- The markers can be chosen in the first linear slot of
the selected controls, keeping all public data. -/
def markers (L : Pool) (d : Fin Wg) : Marks where
  toFun i := levelRow k (L i,0) d
  inj' := by
    intro i j h
    have he := (Fin.natAdd_injective _ _) h
    have ht := congrArg (selfKeyPosition N Wg) he
    simp only [selfKeyPosition_selfKeyColumn,Prod.mk.injEq] at ht
    exact L.injective ht.1

theorem marks_not_public (L : Pool) (d : Fin Wg) (j : Fin pub) :
    row j ∉ Set.range (markers k L d) := by
  rintro ⟨i,he⟩
  have hh := congrArg (NativeOracle.owner k) he
  change NativeOracle.owner k (levelRow k (L i,0) d) = _ at hh
  simp [NativeOracle.owner_level,NativeOracle.owner_public] at hh

theorem public_data (L : Pool) (d : Fin Wg) (p : Entry) (X : Obs)
    (a : Entry) (j : Fin pub) :
    (release k L p (markers k L d) X).1 a (row j) = X.1 a (row j) := by
  simp only [release,Matrix.sub_apply,Matrix.add_apply,stamp_public,add_zero,
    tag_out k p _ _ a _ (.inr (marks_not_public k L d j)),sub_zero]

end

/-! ## A linear number of marker bits for the entire fresh key -/

section

open PrecisionGates (twoWidths twoWidths_fits)
open Operational (Reusable)
open Tangent.Clique.Direct.MaskCell.Block.Dimension (raise_dimension)
local notation "ListAt" i:arg l:arg => Fin l ↪ Fin (dimension i)
local notation "Count" i:arg => (55*i/2)
local notation "MarkersAt" i:arg l:arg => Fin l ↪ Fin (count i)

theorem labeled (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P H : Polynomial ℕ) {l : ℕ → ℕ} (L : ∀ i, ListAt i (l i))
    (hs : ∀ᶠ i in atTop, 3*(d (atRoot i)+i) ≤ l i)
    (z : ∀ i, Bits (dimension i) → Bits (l i) → Fin (H.eval i))
    (D : ∀ i, Fin (H.eval i) → ViewObserver i)
    (he : ∀ i j, Mixture (StoredParity.Circuit.wires i) (D i j) (P.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal (mean i (L i) (z i) (D i))) := by
  obtain ⟨ε,hε,h⟩ := RowSwap.price d hd hl (queryPoly P) H
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add hε DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [h,hs] with i hi ht
  exact ENNReal.ofReal_le_ofReal (random i P hi.2 hi.1 (L i) ht (z i) (D i) (he i))

theorem uniform (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P H : Polynomial ℕ) (D : ∀ i, ViewObserver i) (he : Small D P)
    (hc : ∀ᶠ i in atTop, ∃ l, ∃ L : ListAt i l, ∃ p, ∃ J : MarkersAt i l,
      3*(d (atRoot i)+i) ≤ l ∧ p ∉ Set.range L ∧ Codes i L p J (H.eval i) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (NativeProtocol.realGap i (D i))) := by
  obtain ⟨ε,hε,h⟩ := RowSwap.price d hd hl (queryPoly (queryPoly P)) H
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add hε DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [h,hc] with i hi hh
  obtain ⟨l,L,p,J,hL,hp,hr⟩ := hh
  exact ENNReal.ofReal_le_ofReal (bound i P hi.2 hi.1 L hL p hp J (D i) (he i) hr)

theorem original (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P H : Polynomial ℕ) (D : ∀ i, ViewObserver i) (he : Small D P)
    (hc : ∀ᶠ i in atTop, ∃ l, ∃ L : ListAt i l, ∃ p, ∃ J : MarkersAt i l,
      3*(d (atRoot i)+i) ≤ l ∧ p ∉ Set.range L ∧ Codes i L p J (H.eval i) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (NativeProtocol.original_gap i _))
    (negligible_ofReal_add (uniform d hd hl P H D he hc)
      (NativeFlip.zero_to_ideal (raise_dimension hd hl) P D he))

theorem available : ∀ᶠ i in atTop, ∃ L : ListAt i (Count i), ∃ p, p ∉ Set.range L := by
  filter_upwards [ControlSlots.available,eventually_ge_atTop 1] with i hi ht
  obtain ⟨f⟩ := hi
  let L : ListAt i (Count i) := ⟨fun j ↦ f (j,false),
    fun _ _ h ↦ (Prod.mk.inj (f.injective h)).1⟩
  refine ⟨L,f (⟨0,by omega⟩,true),?_⟩
  rintro ⟨j,h⟩
  have hf : false = true := (Prod.mk.inj (f.injective h)).2
  contradiction

theorem linear_family (hl : Hard twoWidths)
    (P H : Polynomial ℕ) (D : ∀ i, ViewObserver i) (he : Small D P)
    (hc : ∀ᶠ i in atTop, ∃ L : ListAt i (Count i), ∃ p, ∃ J : MarkersAt i (Count i),
      p ∉ Set.range L ∧ Codes i L p J (H.eval i) (D i)) :
    Reusable fresh ∧ negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  refine ⟨(PrecisionGates.twoWidths_family hl).1,original twoWidths twoWidths_fits hl P H D he ?_⟩
  filter_upwards [hc,RequestPairs.linear_bound] with i hi ht
  obtain ⟨L,p,J,hp,hL⟩ := hi
  exact ⟨_,L,p,J,by omega,hp,hL⟩

theorem projected (hl : Hard twoWidths)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (he : Small D P)
    (hc : ∀ᶠ i in atTop, ∃ L : ListAt i (Count i), ∃ p, ∃ d, p ∉ Set.range L ∧
      ∀ X Y, release i L p (markers i L d) X = release i L p (markers i L d) Y →
        accept (liftObserver (native i) (dimension i) (publicSamples i) (D i)) X =
        accept (liftObserver (native i) (dimension i) (publicSamples i) (D i)) Y) :
    Reusable fresh ∧ negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply linear_family hl P 1 D he
  filter_upwards [hc] with i hi
  obtain ⟨L,p,d,hp,hL⟩ := hi
  rw [Polynomial.eval_one]
  exact ⟨L,p,markers i L d,hp,codes_of_release i L p hp _ _ hL⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.MaskCoins
