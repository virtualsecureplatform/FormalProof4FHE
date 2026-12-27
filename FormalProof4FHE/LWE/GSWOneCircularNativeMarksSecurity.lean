import FormalProof4FHE.LWE.GSWOneCircularNativeMarksLinear

/-! # Hiding a signed perturbation of the unprotected native pairs -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.NativeMarks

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

/-! ## Security with the cover, a nearby key and additional advice -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "adj" => observeBody k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "obs" => HelperEntropy.Observation k

local notation "set" => Finset (Fin (dimension k))

local notation "Graph" => Pairs (dimension k)
local notation "tags" => MarkedCells.Menu k (dimension k)
local notation "opts" t:arg => Bits (dimension k) × MarkedCells.Menu k (dimension k) × t
local notation "source" t:arg => Bits (dimension k) × t
local notation "draw" => HiddenPositions.key k
variable {S J : Type} [Fintype S] [Nonempty S] [Fintype J]

noncomputable def gap (s : Ks) (U : set) (G : Graph) (D : offer) (z : Y) (Z : obs) :=
  |adj D s (sig s - change k G s U + z) - score (translated k s Z) D|

theorem unit (s : Ks) (U : set) (G : Graph) (D : offer) (z : Y) (Z : obs) :
    gap k s U G D z Z ≤ 1 := MarkedCells.unit _ _

noncomputable def bad (U V : set) (G : Graph) : ℝ :=
  if V ⊆ U ∧ covers (indicator U) V G then 0 else 1

noncomputable def affineGap (s t : Ks) (V : set) (G : Graph) (D : offer) (z : Y) (Z : obs) :=
  FreshLabels.deviation k D (offset k G V t z) s + FreshLabels.deviation k D Z s

theorem compare (t : Ks) (U V : set) (G : Graph) (D : offer) (z : Y) (Z : obs) :
    gap k (FreshSphere.flip t U) U G D z Z ≤
      affineGap k (FreshSphere.flip t U) t V G D z Z + bad k U V G := by
  rw [bad]
  split
  next h =>
    rw [add_zero,gap,identity k _ U V G h.1 h.2,HiddenPositions.undo]
    exact (abs_sub_le _ (score fair D) _).trans (add_le_add le_rfl (abs_sub_comm _ _).le)
  exact (unit _ _ _ _ _ _ _).trans
    (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _)))

theorem finite {r d g : ℕ} {ε : ℝ} (hh : Close k d g ε) (U : S → (set))
    (hu : ∀ x, (U x).card ≤ r) (hi : Function.Injective U)
    (V : source S → tags) (u : source S → J)
    (G : opts J → Graph) (D : opts J → offer) (z : opts J → Y) (Z : opts J → obs)
    (hc : Enough k d r (Fintype.card S) (Fintype.card (tags × J)))
    (hD : ∀ a, Mixture wire (D a) g) :
    (𝔼 p : source S, let a := (p.1,V p,u p)
      gap k (draw U p) (U p.2) (G a) (D a) (z a) (Z a)) ≤
      ShortClique.charge k d ε +
        𝔼 p : source S, bad k (U p.2) (V p).val (G (p.1,V p,u p)) := by
  let v (p : source S) := (V p,u p)
  have he := HiddenPositions.energy k (d := d) U hu hi v hc
  have ht := ProjectionTest.translated_bound k _ _ he D (fun j ↦ hh _ (hD j))
  have hf := add_le_add (ht (fun a ↦ offset k (G a) a.2.1.val a.1 (z a))) (ht Z)
  rw [← Finset.expect_add_distrib] at hf
  refine le_trans ?_ (add_le_add hf (le_refl _))
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun _ _ ↦ compare _ _ _ _ _ _ _ _

end

/-! ## Choosing witnesses without revealing additional positions -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "obs" => HelperEntropy.Observation k

local notation "set" => Finset (Fin (dimension k))

local notation "Graph" => Pairs (dimension k)
local notation "tags" => MarkedCells.Menu k (dimension k)
local notation "opts" t:arg => Bits (dimension k) × MarkedCells.Menu k (dimension k) × t
local notation "source" t:arg => Bits (dimension k) × t
local notation "draw" => HiddenPositions.key k
variable {S J : Type} [Fintype S] [Nonempty S] [Fintype J]

def possible (U : set) (G : Graph) := ∃ V : tags, V.val ⊆ U ∧ covers (indicator U) V.val G

noncomputable def select (U : set) (G : Graph) : tags :=
  if h : possible k U G then h.choose else MarkedCells.tag ∅ (by simp)

theorem selected (U : set) (G : Graph) :
    bad k U (select k U G).val G = if possible k U G then 0 else 1 := by
  by_cases h : possible k U G
  · rw [bad,select,dite_eq_left h,ite_eq_left h.choose_spec,ite_eq_left h]
  rw [bad,ite_eq_right h,ite_eq_right (fun hv ↦ h ⟨_,hv⟩)]

variable {r b : ℕ} [NeZero b] (e : Fin r × Fin b ↪ Fin (dimension k))

theorem exceptional (G : Graph) (ht : 0 < MarkMatching.threshold k)
    (hm : 6*G.card ≤ MarkMatching.threshold k * b^2) :
    (𝔼 x, bad k (support e x) (select k (support e x) G).val G) ≤
      (1/2:ℝ)^(MarkMatching.threshold k) := by
  refine le_trans ?_ (MarkMatching.rate e G (MarkMatching.threshold k) ht hm)
  refine Finset.expect_le_expect fun x _ ↦ ?_
  rw [selected]
  by_cases h : possible k (support e x) G
  · rw [ite_eq_left h]
    split <;> norm_num
  have hd : MarkMatching.difficult e G (MarkMatching.threshold k) x := by
    intro V hv hp hc
    apply h
    refine ⟨MarkedCells.tag V ?_,?_,hc⟩
    · unfold capacity
      unfold MarkMatching.threshold at hv
      omega
    intro i hi
    simpa only [secret,indicator,decide_eq_true_eq] using hp i hi
  rw [ite_eq_right h,ite_eq_left hd]

noncomputable def chosen (G : Ks → Graph) (p : source (Draw r b)) : tags :=
  select k (support e p.2) (G p.1)

noncomputable def testGap (G : Ks → Graph) (u : source (Draw r b) → J)
    (D : opts J → offer) (z : opts J → Y) (Z : opts J → obs) :=
  𝔼 p : source (Draw r b), let a := (p.1,chosen k e G p,u p)
    gap k (draw (support e) p) (support e p.2) (G p.1) (D a) (z a) (Z a)

theorem graph {d g : ℕ} {ε : ℝ} (hh : Close k d g ε)
    (G : Ks → Graph) (u : source (Draw r b) → J)
    (D : opts J → offer) (z : opts J → Y) (Z : opts J → obs)
    (hc : Enough k d r (b^r) (Fintype.card (tags × J)))
    (ht : 0 < MarkMatching.threshold k)
    (hm : ∀ t, 6*(G t).card ≤ MarkMatching.threshold k * b^2)
    (hD : ∀ a, Mixture wire (D a) g) :
    testGap k e G u D z Z ≤ ShortClique.charge k d ε + (1/2:ℝ)^(MarkMatching.threshold k) := by
  have he := finite k hh (support e) (fun x ↦ (BlockChoice.size e x).le)
    (BlockChoice.injective e) (chosen k e G) u (fun a ↦ G a.1) D z Z
    (by rw [BlockChoice.volume]; exact hc) hD
  refine he.trans (add_le_add le_rfl ?_)
  rw [← Finset.univ_product_univ,Finset.expect_product]
  exact Finset.expect_le Finset.univ_nonempty (fun t _ ↦ exceptional k e (G t) ht (hm t))

end

/-! ## All layouts of the independent block choices -/

section

variable (k : ℕ)

local notation "Graph" => Pairs (dimension k)
local notation "tags" => MarkedCells.Menu k (dimension k)
local notation "domain" l:arg i:arg => Fin (countAt i l) × Fin (cells i l)
local notation "pts" l:arg i:arg => Draw (countAt i l) (cells i l)
local notation "info" i:arg t:arg => Bits (dimension i) × MarkedCells.Menu i (dimension i) × t
local notation "tt" => MarkMatching.threshold
local notation "Yt" i:arg => StoredParity.Circuit.Correction.Affine.Body i

theorem entropy (l : ℕ) (hl : 1 ≤ l) (hk : 4096 ≤ k) (hg : 128 ≤ order k)
    {J : Type} [Fintype J] (hc : Fintype.card J ≤ 2^MarkedCells.extra k) :
    Enough k (twoWidths (atRoot k)) (countAt k l) (cells k l ^ countAt k l)
      (Fintype.card (tags × J)) := by
  have hm : capacity k ≤ dimension k := by
    rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
    have := Nat.le_self_pow (by decide : 5 ≠ 0) (k+1)
    unfold capacity
    omega
  rw [Fintype.card_prod]
  exact BlockChoice.enough _ _ _ hk hg (BlockChoice.groups k l hl).2
    (BlockChoice.volume_bound k l hl) ((Nat.mul_le_mul_left _ hc).trans
      (MarkedCells.card hg le_rfl hm))

theorem security (l : ℕ) (hl : 1 ≤ l) (h : Hard twoWidths) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (J : Type) [Fintype J] (e : domain l i ↪ Fin (dimension i))
        (G : Bits (dimension i) → Pairs (dimension i))
        (u : Bits (dimension i) × pts l i → J)
        (D : info i J → ViewObserver i) (z : info i J → Yt i)
        (Z : info i J → HelperEntropy.Observation i),
        Fintype.card J ≤ 2^MarkedCells.extra i →
        (∀ a, Mixture (StoredParity.Circuit.wires i) (D a) (P.eval i)) →
        (∀ t, 6*(G t).card ≤ tt i * cells i l ^ 2) →
        testGap i e G u D z Z ≤ ε i := by
  obtain ⟨δ,hd,hδ⟩ := BinaryAux.transfer twoWidths twoWidths_fits h P
  refine ⟨_,negligible_ofReal_add (ShortClique.charge_small hd) MarkMatching.limit,?_⟩
  filter_upwards [hδ,BlockChoice.ready] with i hi hr
  intro J _ e G u D z Z hc hD hG
  have : NeZero (cells i l) := ⟨by unfold cells; positivity⟩
  exact graph i e hi G u D z Z (entropy i l hl hr.1 hr.2 hc)
    (by unfold MarkMatching.threshold; omega) hG hD

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeMarks
