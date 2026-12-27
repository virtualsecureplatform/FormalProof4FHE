import FormalProof4FHE.LWE.GSWOneCircularCountTailsConcentration

/-! # A modular comparison for the short key -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.CountTails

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

/-! ## A game selected by modular linear forms -/

section

open InsideKey (Draw Bound difference change)

theorem inner_range (k : ℕ) (T : Finset (Fin (dimension k))) (hk : atRoot k ≤ k)
    (D : ViewObserver k) (Z : ProbComp (PairRaise.Batch k T)) (v : HelperEntropy.Observation k) :
    0 ≤ inner k T hk D Z v ∧ inner k T hk D Z v ≤ 1 := by
  unfold PairRaise.inner
  constructor
  · exact (expectation_const Z 0).symm.trans_le (Span.mono_E _ fun _ ↦ ENNReal.toReal_nonneg)
  exact (Span.mono_E _ fun _ ↦ ENNReal.toReal_mono ENNReal.one_ne_top
    probOutput_le_one).trans_eq (expectation_const _ _)

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "obs" => HelperEntropy.Observation k

variable (T : Finset (Fin (dimension k)))

local notation "inside" => {i : Fin (dimension k) // i ∈ T} → Bool

variable (hk : atRoot k ≤ k)

theorem range (D : offer) (A B : Draw k T) (x : inside) (v : obs) :
    |change k T hk D A B x v| ≤ 1 := by
  rw [change,abs_le]
  have ha := inner_range k T hk D (A x) v
  have hb := inner_range k T hk D (B x) v
  constructor <;> linarith

noncomputable def low {d L : ℕ} (D : offer) (A B : Draw k T)
    (C : Fin d → (inside)) (V : (Fin d → ZMod L) → obs) :=
  𝔼 x, change k T hk D A B x (V (word L C x))

def Reduced (d L : ℕ) (D : offer) (A B : Draw k T) (δ : ℝ) :=
  ∀ (C : Fin d → (inside)) (V : (Fin d → ZMod L) → obs), |low k T hk D A B C V| ≤ δ

theorem reduce {d : ℕ} (L : ℕ) {D : offer} {A B : Draw k T} {δ : ℝ}
    (h : Bound k T hk d D A B δ) : Reduced k T hk d L D A B δ := by
  intro C V
  have hh := h C (fun a ↦ V (fun j ↦ ((a j).val : ZMod L)))
  have he (x : inside) : word L C x =
      fun j ↦ (((counts k T C x) j).val : ZMod L) := by
    funext j
    exact word_eq L C x j
  simp only [low,he]
  exact hh

theorem apply_loss {J M : Type} [Fintype J] {d L p : ℕ}
    (hL : 0 < L) (hs : 2*Fintype.card J*p ≤ L^2) (C : Fin d → J → Bool)
    (f : (J → Bool) → M → ℝ) (hf : ∀ x v, |f x v| ≤ 1) (v a : (J → Bool) → M)
    (he : ∀ x, Good L C x → v x = a x) :
    |(𝔼 x, f x (v x)) - (𝔼 x, f x (a x))| ≤ 2 * (d * (2 * (1/2:ℝ)^p)) := by
  exact CountTails.compare C hL hs (fun x ↦ f x (v x)) (fun x ↦ f x (a x))
    (fun x ↦ hf x _) (fun x ↦ hf x _) (fun x hx ↦ congrArg (f x) (he x hx))

theorem increase {d L p : ℕ} {D : offer} {A B : Draw k T} {δ : ℝ}
    (hL : 0 < L) (hs : 2*T.card*p ≤ L^2) (h : Reduced k T hk d L D A B δ) :
    Bound k T hk d D A B (δ + 2 * (d * (2 * (1/2:ℝ)^p))) := by
  intro C V
  let U := fun a ↦ V (counts k T C (pick L C a))
  have he (x : inside) (hx : Good L C x) : V (counts k T C x) = U (word L C x) := by
    apply congrArg V
    funext j
    exact Fin.ext (pick_eq hx j).symm
  have hv : |difference k T hk D A B C V - low k T hk D A B C U| ≤
      2 * (d * (2 * (1/2:ℝ)^p)) := by
    have hs' : 2*Fintype.card (↥T)*p ≤ L^2 := by rwa [Fintype.card_coe]
    have ht := apply_loss hL hs' C (change k T hk D A B) (range k T hk D A B)
      (fun x ↦ V (counts k T C x)) (fun x ↦ U (word L C x)) he
    unfold difference low
    convert ht using 6
  have hu := h C U
  exact (abs_le.mpr ⟨by linarith [(abs_le.mp hv).1,(abs_le.mp hu).1],
    by linarith [(abs_le.mp hv).2,(abs_le.mp hu).2]⟩)

end

end

/-! ## Negligible cost for retaining only the low bits of each count -/

section

open PrecisionGates (twoWidths twoWidths_fits)
open InternalCounts (firstSet)
open InsideKey (sample quadratic)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

def exponent (k : ℕ) := reach (logWidth k)
def bits (k h : ℕ) := Nat.clog 2 (Nat.sqrt (2*h*exponent k) + 1)
def radix (k h : ℕ) := 2 ^ bits k h

theorem capacity (k h : ℕ) : 2*h*exponent k ≤ radix k h ^ 2 :=
  (Nat.lt_succ_sqrt' _).le.trans
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) 2)

noncomputable def fee (k d : ℕ) := 2 * ((d:ℝ) * (2 * (1/2:ℝ)^exponent k))

theorem fee_small (d : ℕ → ℕ) (hd : ∀ᶠ i in atTop, d i ≤ dimension i) :
    negligible (fun i ↦ ENNReal.ofReal (fee i (d i))) := by
  refine negligible_of_eventuallyLE ?_ (scaled (4*size) log_decay)
  filter_upwards [hd] with i hi
  apply ENNReal.ofReal_le_ofReal
  simp only [fee,Polynomial.eval_mul,Polynomial.eval_ofNat,size_eq,exponent]
  push_cast
  have hh := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi : (d i:ℝ) ≤ dimension i)
    (show 0 ≤ (1/2:ℝ)^reach (logWidth i) by positivity)
  unfold dimension at hh
  push_cast at hh
  linarith

def Game (k : ℕ) (D : ViewObserver k) (δ : ℝ) :=
  ∀ hk : atRoot k ≤ k, Reduced k (firstSet k) hk (twoWidths (atRoot k))
    (radix k (firstSet k).card) D
      (sample k (firstSet k) (quadratic k (firstSet k))) (sample k (firstSet k) 0) δ

theorem equivalent (D : ∀ i, ViewObserver i) :
    (∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
        ∀ᶠ i in atTop, InsideKey.Game i (D i) (δ i)) ↔
    (∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
        ∀ᶠ i in atTop, Game i (D i) (δ i)) := by
  constructor
  · rintro ⟨δ,hδ,hg⟩
    refine ⟨δ,hδ,?_⟩
    filter_upwards [hg] with i hi hk
    exact reduce i _ hk _ (hi hk)
  rintro ⟨δ,hδ,hg⟩
  have hf := fee_small (fun i ↦ twoWidths (atRoot i)) (by
    filter_upwards [smaller] with i hi
    refine (twoWidths_fits _).trans ?_
    rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq,
      Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hi) 5))
  refine ⟨_,negligible_ofReal_add hδ hf,?_⟩
  filter_upwards [hg] with i hi hk
  exact increase i _ hk (by unfold radix; positivity) (capacity i _) (hi hk)

theorem original (hl : Hard twoWidths) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hD : Small D P) (δ : ℕ → ℝ)
    (hδ : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (h : ∀ᶠ i in atTop, Game i (D i) (δ i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i))) := by
  obtain ⟨u,hu,hg⟩ := (equivalent D).mpr ⟨δ,hδ,h⟩
  exact InsideKey.original hl P D hD u hu hg

end

end FormalProof4FHE.LWE.GSWOneCircular.CountTails
