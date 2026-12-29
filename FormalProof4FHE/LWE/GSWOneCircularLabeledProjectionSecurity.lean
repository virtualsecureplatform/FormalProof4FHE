import FormalProof4FHE.LWE.GSWOneCircularLabeledProjectionCommon

/-! # A label may jointly choose an observer and translation -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LabeledProjection
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage
open NativeSpread (SmallCost)
open FreeSet (aux)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open NativeLift (work)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open IntervalCover (noise radiusAt)

open OuterLWE (value predicted Factors draw)

/-! ## Observer and translation chosen jointly by a label -/

section

open NativeDiagonal (probe)
open DigitSlice (layer avg)
open RowColumn (panel)
open FreshEntropy (before)
open LocalReserve (average total triangle convex)
open ProjectionTest (Energy)

open ProjectedBatch (rate branch exact_slice atStep begin_eq end_eq)
section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "W" => width k
local notation "RingK" => ZMod (modulus k)
local notation "Col" => Fin (count k)
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Obs" => HelperEntropy.Observation k
local notation "idealView" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "χ" => noise k
local notation "μ" => draw k (noise k) (FreeSet.index k) (aux k)

variable {S J : Type} [Fintype S] [Nonempty S] (key : S → Bits (dimension k)) (tag : S → J)
variable {β : ℝ} (h : Energy k key tag (aux k) β) (D : J → ViewObserver k)
  {ε : ℝ} (hc : ∀ i : J, Simulates k (D i) ε)
include h hc

theorem coefficient (c : Col) (j : ℕ) (z : J → Obs) (y : RingK) :
    (𝔼 x, |probe (key x)
      (fun a ↦ branch k χ (D (tag x)) c j (key x) (z (tag x)) a y)|) ≤ ε + β := by
  let g := fun (a : J) (s : Ks) (X : Obs) ↦
    probe s (panel k (D a) c j (fun _ ↦ z a) (X + (0,Pi.single c y)) s)
  have hb : (𝔼 x, |expectation μ (fun X ↦ g (tag x) (key x) (X (key x)))|) ≤ β := by
    refine convex μ (fun X x ↦ g (tag x) (key x) (X (key x))) ?_
    intro X hX
    obtain ⟨C,b,hv⟩ := OuterLWE.factors k χ (FreeSet.index k) (aux k) X hX
    simp only [hv]
    refine h C (fun a t s ↦ g a s (b t)) ?_
    intro a t
    have ht := FreshEntropy.unit k (D a) c j (z a) (b t + (0,Pi.single c y))
    dsimp [g,RowColumn.panel]
    exact ht
  refine le_trans ?_ (add_le_add le_rfl hb)
  rw [← Finset.expect_const (ι := S) Finset.univ_nonempty ε,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun x _ ↦ ?_
  unfold g
  rw [← ProjectedBatch.model k μ (D (tag x)) c j (key x) (fun _ ↦ z (tag x)) y]
  exact RowColumn.continuity k (key x) _ _ fun _ ↦ hc (tag x) (key x) _

theorem digit (c : Col) (j : ℕ) (z : J → Obs) :
    (𝔼 x, |layer k j (rate k χ (D (tag x)) c (key x) (z (tag x))) 0|) ≤
      (ε+β) + (ε+β) := by
  let G := fun (u : ℕ) (x : S) ↦
    probe (key x) (fun a ↦ avg k u (branch k χ (D (tag x)) c j (key x) (z (tag x)) a) 0)
  have hb (u : ℕ) : (𝔼 x, |G u x|) ≤ ε+β := by
    simp only [G,RowColumn.probe_avg]
    exact average (fun x (b : RingK) ↦ probe (key x)
      (fun a ↦ branch k χ (D (tag x)) c j (key x) (z (tag x)) a (2^u*b)))
      (fun b ↦ coefficient k key tag h D hc c j z (2^u*b))
  have he (x : S) : layer k j (rate k χ (D (tag x)) c (key x) (z (tag x))) 0 =
      G (j+1) x - G j x := by
    rw [← exact_slice]
    exact NativeDiagonal.probe_linear (key x) _ _
  simp_rw [he]
  exact triangle _ _ (hb _) (hb _)

theorem column (z : J → Obs) (c : Col) :
    (𝔼 x, |atStep k χ (D (tag x)) (z (tag x)) (key x) c.val -
      atStep k χ (D (tag x)) (z (tag x)) (key x) (c.val+1)|) ≤
      W * ((ε+β) + (ε+β)) := by
  let Z (v : Y) (a : J) := z a + (0,before k c.val v)
  let F (v : Y) (x : S) := rate k χ (D (tag x)) c (key x) (Z v (tag x))
  have he (x : S) : atStep k χ (D (tag x)) (z (tag x)) (key x) c.val -
      atStep k χ (D (tag x)) (z (tag x)) (key x) (c.val+1) =
        𝔼 v, ∑ j ∈ Finset.Ico 0 W, layer k j (F v x) 0 := by
    rw [ProjectedBatch.next]
    simp_rw [← DigitSlice.telescope k (F _ x) 0 (Nat.zero_le W)]
    rw [Finset.expect_sub_distrib]
    simp only [F,Z,atStep,ProjectedBatch.rate,Pi.single_zero,show (0,0) = (0:Obs) from rfl,add_zero]
  simp_rw [he]
  refine average (fun x v ↦ ∑ j ∈ Finset.Ico 0 W, layer k j (F v x) 0) ?_
  intro v
  have ht := total (Finset.Ico 0 W) (fun x j ↦ layer k j (F v x) 0)
    (fun j _ ↦ digit k key tag h D hc c j (Z v))
  rw [Nat.card_Ico,Nat.sub_zero] at ht
  exact ht

theorem translated_bound (z : J → Obs) :
    (𝔼 x, |value k χ (D (tag x)) (key x) (z (tag x)) - score idealView (D (tag x))|) ≤
      FreshEntropy.loss k * (ε+β) := by
  let a := (W:ℝ) * ((ε+β) + (ε+β))
  let f (x : S) := atStep k χ (D (tag x)) (z (tag x)) (key x)
  have ht : ∀ j ≤ count k, (𝔼 x, |f x 0 - f x j|) ≤ (j:ℝ) * a := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      refine le_trans ?_ (add_le_add (ih (Nat.le_of_succ_le hj))
        (column k key tag h D hc z ⟨j,hj⟩))
      rw [← Finset.expect_add_distrib]
      exact Finset.expect_le_expect fun x _ ↦ abs_sub_le _ (f x j) _
  have hs := ht _ le_rfl
  simp only [f,begin_eq,end_eq] at hs
  refine hs.trans (le_of_eq ?_)
  unfold a FreshEntropy.loss
  ring

theorem difference (z y : J → Obs) :
    (𝔼 x, |value k χ (D (tag x)) (key x) (z (tag x)) -
      value k χ (D (tag x)) (key x) (y (tag x))|) ≤
      FreshEntropy.loss k * (ε+β) + FreshEntropy.loss k * (ε+β) := by
  refine le_trans ?_ (add_le_add (translated_bound k key tag h D hc z)
    (translated_bound k key tag h D hc y))
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun _ _ ↦ (abs_sub_le _ _ _).trans
    (add_le_add le_rfl (abs_sub_comm _ _).le)

end

end

/-! ## Security with labeled observers and affine translations -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "Obs" => HelperEntropy.Observation k
local notation "Ks" => Bits (dimension k)
local notation "rows" => Finset (Fin (dimension k))
local notation "wire" => StoredParity.Circuit.wires k
local notation "idealView" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)

def Budget (m : ℕ) (ε : ℝ) :=
  ∀ {d b : ℕ} {L : Type} [Fintype L] (key : Bits d → Ks) (t : Ks) (H : rows)
    (tag : Bits d → L) (F : L → offer) (z : L → Obs),
    Function.Injective key → (∀ x i, i ∉ H → key x i = t i) →
    Fintype.card L ≤ 2^b → SeedBudget.Enough k H.card d b →
    (∀ l, Mixture wire (F l) m) →
      (𝔼 x, |value k (noise k) (F (tag x)) (key x) (z (tag x)) -
        score idealView (F (tag x))|) ≤ ε

theorem bound {m : ℕ} {ε : ℝ} (hc : ∀ F : offer, Mixture wire F m → Simulates k F ε) :
    Budget k m (IntervalFifteen.price k ε) := by
  intro d b L _ key t H tag F z hk hu ht hs hf
  have he := SeedBudget.energy k key hk tag ht H t hu hs
  exact translated_bound k key tag he F (fun i ↦ hc _ (hf i)) z

theorem close {ε : ℝ} {F : offer} (h : Simulates k F ε) :
    OuterLWE.Close k (noise k) F (aux k) ε :=
  ⟨_,OuterLWE.factors k _ _ _,h⟩

end

theorem uniform (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i, Budget i (P.eval i) (ε i) := by
  obtain ⟨ε,he,hc⟩ := family hl P
  exact ⟨_,IntervalFifteen.price_small he,fun i ↦ bound i (hc i)⟩

end FormalProof4FHE.LWE.GSWOneCircular.LabeledProjection
