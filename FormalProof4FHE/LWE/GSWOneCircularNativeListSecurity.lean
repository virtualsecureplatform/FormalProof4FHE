import FormalProof4FHE.LWE.GSWOneCircularNativeListSelection

/-! # Selecting response tests using a bounded second moment -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeList
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

open NativeHints (observeBody reserve record restore)
open NativeSketch (residual centered deviation total)
open NativeFixedBody (fixed uniform test)
open GSWQuadraticPreimageGSW

/-! ## Lists of conditional response tests with nonuniform probabilities -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "pub" => publicSamples k

variable (T : Finset (Fin (dimension k)))

local notation "Pos" => Fin (dimension k)
local notation "idealView" => GSWOneCircular.ideal (native k) N pub

variable (U : Finset (Fin (dimension k))) (w : Bits (dimension k))

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark observe_blank)

open Tangent.Clique.Direct.Complement (real_score zero_score)

local notation "Phase" => Bits (dimension k) → Correction.Affine.Body k
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

noncomputable def loss (p : Pos) (f : ViewObserver k) (C : Phase) (s : Ks) (y : Body) :=
  |residual k p f s (C s) y y|

theorem probability {A : Type} (D : ProbComp A) (f : A → ProbComp Bool) :
    0 ≤ score D f ∧ score D f ≤ 1 :=
  ⟨ENNReal.toReal_nonneg,ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one⟩

theorem range (p : Pos) (f : ViewObserver k) (C : Phase) (s : Ks) (y : Body) :
    0 ≤ loss k p f C s y ∧ loss k p f C s y ≤ 1 := by
  refine ⟨abs_nonneg _,?_⟩
  rw [loss,NativeSketch.residual,fixed,← NativeFixedBody.ideal_eq k p y]
  have h₁ := probability idealView (test k p y y f)
  have h₂ : 0 ≤ observeBody k (test k p y y f) s (C s) ∧
      observeBody k (test k p y y f) s (C s) ≤ 1 := probability _ _
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

theorem gather (f : ViewObserver k) (C : Phase) :
    total k f C ≤ ∑ p : Pos, 𝔼 s, 𝔼 y, loss k p f C s y := by
  refine (NativeSketch.collect k f C (fun _ ↦ Equiv.refl _)).trans ?_
  refine Finset.sum_le_sum fun p _ ↦ le_of_eq ?_
  rw [Finset.expect_comm]
  simp only [NativeSketch.charge,Equiv.refl_apply,add_sub_cancel_right,loss]

def Local (f : ViewObserver k) (C : Phase) (b : Body) (z : Ks → Body) :=
  ∃ (L : Type) (_ : Fintype L), 2 * Fintype.card L ≤ NativeHints.budget k ∧
    ∃ (a : Ks → L) (A : L → Mask) (v x : L → Body),
      ∀ s, C s + b - z s = binaryEmbed s ᵥ* A (a s) + v (a s) ∧
        centered k f (z s) = centered k f (x (a s))

theorem uniform_bound (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (p : Fin (dimension i)) (f : ViewObserver i),
        Mixture (StoredParity.Circuit.wires i) f (P.eval i) →
        ∀ C b z, Local i f C b z → (𝔼 s, loss i p f C s (z s)) ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := NativeSketch.per_body hl P
  refine ⟨ε,hε,?_⟩
  filter_upwards [h] with i hi
  intro p f hf C b z hz
  let B := fun s ↦ Equiv.swap b (z s)
  have ht : NativeSketch.Local i f C B b := by
    simpa only [NativeSketch.Local,Local,B,Equiv.swap_apply_left] using hz
  refine le_trans (Finset.expect_le_expect fun s _ ↦ ?_) (hi p f hf C B b ht)
  simp only [NativeSketch.charge,B,Equiv.swap_apply_left,NativeSketch.reparametrize,loss]
  exact le_rfl

def Weighted (f : ViewObserver k) (C : Phase) (I X : Type)
    [Fintype I] [Fintype X] (w : Ks → X → ℝ) (z : Body → Ks → X → Body) :=
  (∀ s x, 0 ≤ w s x) ∧ (∀ s, (𝔼 x, w s x) = 1) ∧
  (∀ s, (𝔼 x, w s x ^ 2) ≤ (Fintype.card I : ℝ)) ∧
  (∀ (s : Ks) (F : Body → ℝ), (𝔼 y, F y) = 𝔼 b, 𝔼 x, w s x * F (z b s x)) ∧
  ∀ (b : Body) (R₀ : I → X) (a : Ks → I), Local k f C b (fun s ↦ z b s (R₀ (a s)))

def Covered (f : ViewObserver k) (C : Phase) :=
  ∃ (I X : Type) (_ : Fintype I) (_ : Nonempty I) (_ : Fintype X) (_ : Nonempty X)
    (w : Ks → X → ℝ) (z : Body → Ks → X → Body), Weighted k f C I X w z

end

/-! ## Circular security from a bound on the squared weights -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Body" => Correction.Affine.Body k

variable (T : Finset (Fin (dimension k)))

local notation "Pos" => Fin (dimension k)

variable (U : Finset (Fin (dimension k))) (w : Bits (dimension k))

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark observe_blank)

open Tangent.Clique.Direct.Complement (real_score zero_score)

local notation "Phase" => Bits (dimension k) → Correction.Affine.Body k
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank levelRow)

theorem estimate (f : ViewObserver k) (C : Phase) (hC : Covered k f C) {ε : ℝ}
    (he : ∀ p b z, Local k f C b z → (𝔼 s, loss k p f C s (z s)) ≤ ε) :
    total k f C ≤ (N:ℝ) * Real.sqrt (2*ε) := by
  obtain ⟨I,X,iI,nI,iX,nX,w,z,h₀,h₁,h₂,h₃,h₄⟩ := hC
  refine (gather k f C).trans ?_
  have h (p : Pos) (_ : p ∈ Finset.univ) :
      (𝔼 s, 𝔼 y, loss k p f C s y) ≤ Real.sqrt (2*ε) := by
    simp_rw [fun s ↦ h₃ s (loss k p f C s)]
    rw [Finset.expect_comm]
    refine Finset.expect_le Finset.univ_nonempty fun b _ ↦ Real.le_sqrt_of_sq_le ?_
    exact select w (fun s x ↦ loss k p f C s (z b s x))
      h₀ h₁ h₂ (fun s _ ↦ range k p f C s _) (fun r a ↦ he p b _ (h₄ b r a))
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum h

theorem small_root {ε : ℕ → ℝ} (hε : negligible (fun i ↦ ENNReal.ofReal (ε i))) :
    negligible (fun i ↦ ENNReal.ofReal ((dimension i:ℝ) * Real.sqrt (2*ε i))) := by
  suffices h : negligible (fun i ↦ ENNReal.ofReal (Real.sqrt (2*ε i))) by
    simpa only [size_eq] using scaled size h
  apply SearchFiber.decay_of_square _ (fun i ↦ Real.sqrt_nonneg _)
  refine negligible_of_le ?_ (negligible_ofReal_add hε hε)
  intro i
  rw [Real.sq_sqrt',two_mul]
  rcases le_total 0 (ε i + ε i) with hi|hi
  · rw [max_eq_left hi]
  rw [max_eq_right hi,ENNReal.ofReal_zero]
  exact bot_le

def Approx (f : ViewObserver k) (δ : ℝ) :=
  ∃ C : Phase, Covered k f C ∧ ∀ s, |observe k f s s - observeBody k f s (C s)| ≤ δ

theorem family (hl : Hard dimension) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) {δ : ℕ → ℝ} (hδ : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (ha : ∀ᶠ i in atTop, Approx i (f i) (δ i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  obtain ⟨ε,hε,he⟩ := uniform_bound hl P
  obtain ⟨η,hη,ht⟩ := NativeSketch.base_bound hl P
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add (negligible_ofReal_add hδ (small_root hε)) hη)
  filter_upwards [he,ht,ha] with i hi hu h
  obtain ⟨C,hC,hc⟩ := h
  apply ENNReal.ofReal_le_ofReal
  refine (NativeHints.actual_le _ _).trans ((NativeSketch.comparison i _ _ hc).trans ?_)
  exact add_le_add (add_le_add le_rfl
    (estimate i _ _ hC (fun p ↦ hi p _ (hf i) C))) (hu _ (hf i))

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeList
