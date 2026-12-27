import FormalProof4FHE.LWE.GSWOneCircularLocalReserveInterior

/-! # Fresh-security estimates for the fixed exterior -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.LocalReserve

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
open NativeAux (combined mix)
open JointCompression (Close)
open FreshEntropy (reserve)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (smaller square_bound)
open HelperEntropy (padding high high_bound modulus_split)
open NativeHints (penalty)
open BoundedMoment
open StoredParity.Circuit.Correction.Worst.Padding.Amplify (swapE)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix.Roll.Wet (supported)
open StoredParity.Circuit.Correction.Affine.Lossy (flood)
open PairBalance (test)

open PairRaise (Pair standard inner Safe)

open InsideKey (counts countOn)

open InsideKey (assemble restrict)
open CountTails (word pick Good exponent radix bits fee)
open NativeDiagonal (probe)
open DigitSlice (layer avg addAt)
open RowColumn (panel rate branch compressed)
open FreshEntropy (atStep before)

/-! ## Uniform column coefficients on a fixed exterior string -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Q" => ZMod (modulus k)
local notation "Cols" => Fin (count k)
local notation "obs" => HelperEntropy.Observation k

variable (T : Finset (Fin (dimension k)))

local notation "inside" => {i : Fin (dimension k) // i ∈ T} → Bool
local notation "tiny" => (1/2:ℝ)^k

local notation "join" => assemble k T
local notation "pay" d:arg ε:arg => (ε + fee k d + (1/2:ℝ)^k)
variable (l : Label k T)

theorem model {d : ℕ} (h : Fits k T d) (D : offer) (c : Cols) (j : ℕ) (z : obs) (y : Q) :
    (𝔼 x, |probe (join l x)
      (fun a ↦ compressed k d D c j (join l x) z a y)|) ≤ fee k d + tiny := by
  let g := fun (s : Ks) (X : obs) ↦
    probe s (panel k D c j (fun _ ↦ z) (X + (0,Pi.single c y)) s)
  refine bound k T l h g ?_
    (fun s ↦ probe s (fun a ↦ compressed k d D c j s z a y)) ?_
  · intro X
    have ht := FreshEntropy.unit k D c j z (X + (0,Pi.single c y))
    dsimp [g,RowColumn.panel]
    exact ht
  intro s
  exact RowColumn.model k d D c j s (fun _ ↦ z) y

theorem coefficient {d : ℕ} (h : Fits k T d) (D : offer) (c : Cols) (j : ℕ) (z : obs) (y : Q)
    {ε : ℝ} (hc : SourceRank.Close k d D ε) :
    (𝔼 x, |probe (join l x)
      (fun a ↦ branch k D c j (join l x) z a y)|) ≤ pay d ε := by
  rw [add_assoc]
  refine le_trans ?_ (add_le_add le_rfl (model k T l h D c j z y))
  rw [← Finset.expect_const (ι := (inside)) Finset.univ_nonempty ε,← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun x _ ↦ RowColumn.continuity k (join l x) _ _
    (fun _ ↦ hc (join l x) _)

end

/-! ## From a digit to a column under the local bound -/

section

variable {A B : Type} [Fintype A] [Fintype B]

theorem average [Nonempty B] (f : A → B → ℝ) {δ : ℝ}
    (h : ∀ b, (𝔼 a, |f a b|) ≤ δ) : (𝔼 a, |𝔼 b, f a b|) ≤ δ := by
  refine (Finset.expect_le_expect fun _ _ ↦ Finset.abs_expect_le _ _).trans ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun _ _ ↦ h _

omit [Fintype B] in
theorem total (S : Finset B) (f : A → B → ℝ) {δ : ℝ}
    (h : ∀ b ∈ S, (𝔼 a, |f a b|) ≤ δ) : (𝔼 a, |∑ b ∈ S, f a b|) ≤ S.card * δ := by
  refine (Finset.expect_le_expect fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.expect_sum_comm]
  exact (Finset.sum_le_sum h).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])

theorem triangle (f g : A → ℝ) {δ θ : ℝ}
    (hf : (𝔼 a, |f a|) ≤ δ) (hg : (𝔼 a, |g a|) ≤ θ) :
    (𝔼 a, |f a - g a|) ≤ δ + θ := by
  refine le_trans ?_ (add_le_add hf hg)
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun _ _ ↦ abs_sub _ _

end

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Q" => ZMod (modulus k)
local notation "Cols" => Fin (count k)
local notation "obs" => HelperEntropy.Observation k

local notation "W" => width k
variable (T : Finset (Fin (dimension k)))

local notation "inside" => {i : Fin (dimension k) // i ∈ T} → Bool

local notation "join" => assemble k T
local notation "pay" d:arg ε:arg => (ε + fee k d + (1/2:ℝ)^k)
variable (l : Label k T)

theorem digit {d : ℕ} (h : Fits k T d) (D : offer) (c : Cols) (j : ℕ) (z : obs)
    {ε : ℝ} (hc : SourceRank.Close k d D ε) :
    (𝔼 x, |layer k j (rate k D c (join l x) z) 0|) ≤ pay d ε + pay d ε := by
  let G := fun (u : ℕ) (x : inside) ↦
    probe (join l x) (fun a ↦ avg k u (branch k D c j (join l x) z a) 0)
  have hb (u : ℕ) : (𝔼 x, |G u x|) ≤ pay d ε := by
    simp only [G,RowColumn.probe_avg]
    exact average (fun x (b : Q) ↦ probe (join l x)
      (fun a ↦ branch k D c j (join l x) z a (2^u*b)))
      (fun b ↦ coefficient k T l h D c j z (2^u*b) hc)
  have he (x : inside) : layer k j (rate k D c (join l x) z) 0 = G (j+1) x - G j x := by
    rw [← RowColumn.exact_slice]
    exact NativeDiagonal.probe_linear (join l x) _ _
  simp_rw [he]
  exact triangle _ _ (hb _) (hb _)

theorem column {d : ℕ} (h : Fits k T d) (D : offer) (z : obs) (c : Cols) {ε : ℝ}
    (hc : SourceRank.Close k d D ε) :
    (𝔼 x, |atStep k D z (join l x) c.val - atStep k D z (join l x) (c.val+1)|) ≤
      W * (pay d ε + pay d ε) := by
  let F (v : Y) (s : Ks) := rate k D c s (z + (0,before k c.val v))
  have he (s : Ks) :
      atStep k D z s c.val - atStep k D z s (c.val+1) =
        𝔼 v, ∑ j ∈ Finset.Ico 0 W, layer k j (F v s) 0 := by
    rw [FreshEntropy.next]
    simp_rw [← DigitSlice.telescope k (F _ s) 0 (Nat.zero_le W)]
    rw [Finset.expect_sub_distrib]
    simp only [F,atStep,RowColumn.rate,Pi.single_zero,show (0,0) = (0:obs) from rfl,add_zero]
  simp_rw [he]
  refine average (fun x v ↦ ∑ j ∈ Finset.Ico 0 W, layer k j (F v (join l x)) 0) ?_
  intro v
  have ht := total (Finset.Ico 0 W) (fun x j ↦ layer k j (F v (join l x)) 0)
    (fun j _ ↦ digit k T l h D c j (z + (0,before k c.val v)) hc)
  rw [Nat.card_Ico,Nat.sub_zero] at ht
  exact ht

end

/-! ## The fresh comparison at every fixed exterior assignment -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Pub" => publicSamples k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "obs" => HelperEntropy.Observation k

local notation "W" => width k
variable (T : Finset (Fin (dimension k)))

local notation "I" => Label k T

local notation "join" => assemble k T
local notation "pay" d:arg ε:arg => (ε + fee k d + (1/2:ℝ)^k)
variable (l : Label k T)

noncomputable def price (k d : ℕ) (ε : ℝ) :=
  FreshEntropy.loss k * (ε + fee k d + (1/2:ℝ)^k)

theorem finite {d : ℕ} (h : Fits k T d) (D : offer) (z : obs) {ε : ℝ}
    (hc : SourceRank.Close k d D ε) :
    (𝔼 x, FreshLabels.deviation k D z (join l x)) ≤ price k d ε := by
  let a := (W:ℝ) * (pay d ε + pay d ε)
  have ht : ∀ j ≤ count k,
      (𝔼 x, |atStep k D z (join l x) 0 - atStep k D z (join l x) j|) ≤ (j:ℝ) * a := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      refine le_trans ?_ (add_le_add (ih (Nat.le_of_succ_le hj))
        (column k T l h D z ⟨j,hj⟩ hc))
      rw [← Finset.expect_add_distrib]
      exact Finset.expect_le_expect fun x _ ↦ abs_sub_le _ (atStep k D z (join l x) j) _
  have hs := ht _ le_rfl
  simp only [FreshEntropy.begin_eq,FreshEntropy.end_eq] at hs
  refine hs.trans (le_of_eq ?_)
  unfold a price FreshEntropy.loss
  ring

theorem exterior {d g : ℕ} {ε : ℝ} (h : Fits k T d)
    (hc : Close k d g ε) (D : I → offer) (z : I → obs)
    (hD : ∀ i, Mixture wire (D i) g) :
    (𝔼 s, FreshLabels.deviation k (D (record k T s)) (z (record k T s)) s) ≤
      price k d ε := by
  rw [InsideKey.uniform k T]
  simp only [InsideKey.record_eq]
  exact Finset.expect_le Finset.univ_nonempty fun i _ ↦
    finite k T i h (D i) (z i) (hc _ (hD i))

theorem ordinary {d g : ℕ} {ε : ℝ} (h : Fits k T d) (hc : Close k d g ε)
    (D : offer) (hD : Mixture wire D g) :
    NativeHints.comparison k T D ≤ price k d ε + price k d ε := by
  have hu := exterior k T h hc (fun _ ↦ D) (adjust k T) (fun _ ↦ hD)
  have hv := exterior k T h hc (fun _ ↦ D) (fun _ ↦ stamp (native k) Pub (blank k)) (fun _ ↦ hD)
  refine le_trans ?_ (add_le_add hu hv)
  rw [NativeHints.comparison,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [NativeHints.proxy_body,as_message]
  exact (abs_sub_le _ (score fair D) _).trans (add_le_add le_rfl (abs_sub_comm _ _).le)

end

end FormalProof4FHE.LWE.GSWOneCircular.LocalReserve
