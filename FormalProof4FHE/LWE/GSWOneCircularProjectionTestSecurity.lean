import FormalProof4FHE.LWE.GSWOneCircularLocalReserveSecurity

/-! # A projected energy test for arbitrary labels -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.ProjectionTest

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

/-! ## The projected energy test for arbitrary public labels -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Q" => ZMod (modulus k)
local notation "Cols" => Fin (count k)
local notation "obs" => HelperEntropy.Observation k
local notation "im" d:arg => BinaryAux.Image k d
local notation "mat" d:arg => Fin d → Bits (dimension k)

variable {S J : Type} [Fintype S] [Nonempty S] (key : S → Bits (dimension k)) (tag : S → J)

/-- The projected state and the public label together select a vector of
squared norm at most one. Bound its entry indexed by the actual key. -/
def Energy (d : ℕ) (β : ℝ) :=
  ∀ (C : mat d) (f : J → im d → Ks → ℝ), (∀ a z, (∑ s, f a z s ^ 2) ≤ 1) →
    (𝔼 x, |f (tag x) (BinaryAux.code C (key x)) (key x)|) ≤ β

omit [Nonempty S] in
theorem model {d : ℕ} {β : ℝ} (h : Energy k key tag d β) (D : J → offer)
    (c : Cols) (j : ℕ) (z : J → obs) (y : Q) :
    (𝔼 x, |probe (key x)
      (fun a ↦ compressed k d (D (tag x)) c j (key x) (z (tag x)) a y)|) ≤ β := by
  let g := fun (a : J) (s : Ks) (X : obs) ↦
    probe s (panel k (D a) c j (fun _ ↦ z a) (X + (0,Pi.single c y)) s)
  have he (x : S) : probe (key x)
      (fun a ↦ compressed k d (D (tag x)) c j (key x) (z (tag x)) a y) =
      expectation (BinaryAux.draw k d) (fun X ↦ g (tag x) (key x) (X (key x))) :=
    RowColumn.model k d (D (tag x)) c j (key x) (fun _ ↦ z (tag x)) y
  simp_rw [he]
  refine convex (BinaryAux.draw k d) (fun X x ↦ g (tag x) (key x) (X (key x))) ?_
  intro X hX
  obtain ⟨C,V,hv⟩ := JointCompression.project k d X hX
  simp only [hv]
  refine h C (fun a t s ↦ g a s (V t)) ?_
  intro a t
  have ht := FreshEntropy.unit k (D a) c j (z a) (V t + (0,Pi.single c y))
  dsimp [g,RowColumn.panel]
  exact ht

theorem coefficient {d : ℕ} {β : ℝ} (h : Energy k key tag d β) (D : J → offer)
    (c : Cols) (j : ℕ) (z : J → obs) (y : Q)
    {ε : ℝ} (hc : ∀ a, SourceRank.Close k d (D a) ε) :
    (𝔼 x, |probe (key x)
      (fun a ↦ branch k (D (tag x)) c j (key x) (z (tag x)) a y)|) ≤ ε + β := by
  refine le_trans ?_ (add_le_add le_rfl (model k key tag h D c j z y))
  rw [← Finset.expect_const (ι := S) Finset.univ_nonempty ε,← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun x _ ↦ RowColumn.continuity k (key x) _ _
    (fun _ ↦ hc _ (key x) _)

end

/-! ## Full fresh comparisons for labels passing the projected test -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Pub" => publicSamples k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Q" => ZMod (modulus k)
local notation "Cols" => Fin (count k)
local notation "fix" => observe k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "obs" => HelperEntropy.Observation k

local notation "W" => width k
variable {S J : Type} [Fintype S] [Nonempty S] (key : S → Bits (dimension k)) (tag : S → J)

variable {d : ℕ} {β : ℝ} (h : Energy k key tag d β) (D : J → ViewObserver k)
  {ε : ℝ} (hc : ∀ a, SourceRank.Close k d (D a) ε)
include h hc

theorem digit (c : Cols) (j : ℕ) (z : J → obs) :
    (𝔼 x, |layer k j (rate k (D (tag x)) c (key x) (z (tag x))) 0|) ≤
      (ε+β) + (ε+β) := by
  let G := fun (u : ℕ) (x : S) ↦
    probe (key x) (fun a ↦ avg k u (branch k (D (tag x)) c j (key x) (z (tag x)) a) 0)
  have hb (u : ℕ) : (𝔼 x, |G u x|) ≤ ε+β := by
    simp only [G,RowColumn.probe_avg]
    exact average (fun x (b : Q) ↦ probe (key x)
      (fun a ↦ branch k (D (tag x)) c j (key x) (z (tag x)) a (2^u*b)))
      (fun b ↦ coefficient k key tag h D c j z (2^u*b) hc)
  have he (x : S) : layer k j (rate k (D (tag x)) c (key x) (z (tag x))) 0 =
      G (j+1) x - G j x := by
    rw [← RowColumn.exact_slice]
    exact NativeDiagonal.probe_linear (key x) _ _
  simp_rw [he]
  exact triangle _ _ (hb _) (hb _)

theorem column (z : J → obs) (c : Cols) :
    (𝔼 x, |atStep k (D (tag x)) (z (tag x)) (key x) c.val -
      atStep k (D (tag x)) (z (tag x)) (key x) (c.val+1)|) ≤
      W * ((ε+β) + (ε+β)) := by
  let Z (v : Y) (a : J) := z a + (0,before k c.val v)
  let F (v : Y) (x : S) := rate k (D (tag x)) c (key x) (Z v (tag x))
  have he (x : S) : atStep k (D (tag x)) (z (tag x)) (key x) c.val -
      atStep k (D (tag x)) (z (tag x)) (key x) (c.val+1) =
        𝔼 v, ∑ j ∈ Finset.Ico 0 W, layer k j (F v x) 0 := by
    rw [FreshEntropy.next]
    simp_rw [← DigitSlice.telescope k (F _ x) 0 (Nat.zero_le W)]
    rw [Finset.expect_sub_distrib]
    simp only [F,Z,atStep,RowColumn.rate,Pi.single_zero,show (0,0) = (0:obs) from rfl,add_zero]
  simp_rw [he]
  refine average (fun x v ↦ ∑ j ∈ Finset.Ico 0 W, layer k j (F v x) 0) ?_
  intro v
  have ht := total (Finset.Ico 0 W) (fun x j ↦ layer k j (F v x) 0)
    (fun j _ ↦ digit k key tag h D hc c j (Z v))
  rw [Nat.card_Ico,Nat.sub_zero] at ht
  exact ht

theorem translated_bound (z : J → obs) :
    (𝔼 x, FreshLabels.deviation k (D (tag x)) (z (tag x)) (key x)) ≤
      FreshEntropy.loss k * (ε+β) := by
  let a := (W:ℝ) * ((ε+β) + (ε+β))
  let f (x : S) := atStep k (D (tag x)) (z (tag x)) (key x)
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
  simp only [f,FreshEntropy.begin_eq,FreshEntropy.end_eq] at hs
  refine hs.trans (le_of_eq ?_)
  unfold a FreshEntropy.loss
  ring

theorem messages (a b : J → Ks) :
    (𝔼 x, |fix (D (tag x)) (key x) (a (tag x)) -
      fix (D (tag x)) (key x) (b (tag x))|) ≤
      FreshEntropy.loss k * (ε+β) + FreshEntropy.loss k * (ε+β) := by
  have hv (v : J → Ks) := translated_bound k key tag h D hc (fun j ↦ stamp (native k) Pub (v j))
  refine le_trans ?_ (add_le_add (hv a) (hv b))
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun x _ ↦ ?_
  rw [as_message,as_message]
  exact (abs_sub_le _ (score fair (D (tag x))) _).trans
    (add_le_add le_rfl (abs_sub_comm _ _).le)

end

/-! ## Pooling translated supports with an approximate projection -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "im" d:arg => BinaryAux.Image k d
local notation "mat" d:arg => Fin d → Bits (dimension k)

local notation "tiny" => (1/2:ℝ)^k

variable {T S J B : Type} [Fintype T] [Fintype S] [Fintype J] [Fintype B]
variable [Nonempty T] [Nonempty S]

def Near (key : T × S → Ks) (d : ℕ) (B : Type) (δ : ℝ) :=
  ∀ C : mat d, ∃ (a : T → S → B) (v : T → B → im d),
    (𝔼 t, 𝔼 x, if BinaryAux.code C (key (t,x)) = v t (a t x) then (0:ℝ) else 1) ≤ δ

def label (u : T × S → J) (p : T × S) := (p.1,u p)

theorem pooled (key : T × S → Ks) (h : ∀ t, Function.Injective (fun x ↦ key (t,x)))
    (u : T × S → J) {d : ℕ} {δ : ℝ} (hc : Near k key d B δ)
    (hs : Fintype.card J * Fintype.card B * 2^(2*k) ≤ Fintype.card S) :
    Energy k key (label u) d (tiny + δ) := by
  intro C f hf
  obtain ⟨a,v,hv⟩ := hc C
  let g (t : T) (x : S) := f (t,u (t,x)) (v t (a t x)) (key (t,x))
  have ht (t : T) : (𝔼 x, |g t x|) ≤ tiny := by
    refine selection k (fun x ↦ (u (t,x),a t x))
      (fun r x ↦ f (t,r.1) (v t r.2) (key (t,x))) ?_ ?_
    · intro r
      exact LocalReserve.unit _ (hf _ _) _ (h t)
    rwa [Fintype.card_prod]
  have hm : (𝔼 t, 𝔼 x, |g t x|) ≤ tiny := Finset.expect_le Finset.univ_nonempty fun t _ ↦ ht t
  refine le_trans ?_ (add_le_add hm hv)
  rw [← Finset.univ_product_univ,Finset.expect_product,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun t _ ↦ ?_
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun x _ ↦ ?_
  split
  next hh => simp only [hh,g,label,add_zero,le_refl]
  exact (LocalReserve.entry k _ (hf _ _) _).trans (le_add_of_nonneg_left (abs_nonneg _))

end

/-! ## A uniform rate for all projected labels -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "fix" => observe k

local notation "tiny" => (1/2:ℝ)^k

def Private (d g : ℕ) (δ ε : ℝ) :=
  ∀ (S J : Type) [Fintype S] [Nonempty S] (key : S → Ks) (tag : S → J)
    (D : J → offer) (a b : J → Ks),
    Energy k key tag d (tiny + δ) → (∀ j, Mixture wire (D j) g) →
    (𝔼 x, |fix (D (tag x)) (key x) (a (tag x)) -
      fix (D (tag x)) (key x) (b (tag x))|) ≤ ε

theorem private_at {d g : ℕ} {δ ε : ℝ} (hc : Close k d g ε) :
    Private k d g δ (FreshEntropy.loss k * (ε + δ + tiny) +
      FreshEntropy.loss k * (ε + δ + tiny)) := by
  intro S J _ _ key tag D a b h hD
  rw [add_assoc,add_comm δ]
  exact messages k key tag h D (fun j ↦ hc _ (hD j)) a b

end

theorem family (dims : ℕ → ℕ) (hd : ∀ j, dims j ≤ dimension j)
    (hl : Hard dims) (P : Polynomial ℕ) (δ : ℕ → ℝ)
    (hδ : negligible (fun i ↦ ENNReal.ofReal (δ i))) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, Private i (dims (atRoot i)) (P.eval i) (δ i) (ε i) := by
  obtain ⟨ρ,hr,h⟩ := BinaryAux.transfer dims hd hl P
  have ht := FreshEntropy.small (negligible_ofReal_add hr hδ)
  refine ⟨_,negligible_ofReal_add ht ht,?_⟩
  filter_upwards [h] with i hi
  exact private_at i hi

end FormalProof4FHE.LWE.GSWOneCircular.ProjectionTest
