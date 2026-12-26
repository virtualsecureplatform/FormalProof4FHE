import FormalProof4FHE.LWE.GSWOneCircularOrientationResidualBounds

/-! # Security from rare communication overflows on independent inputs -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OrientationResidual
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open HelperEntropy (padding)
open Mini.Remix (atRoot smaller)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open TFHE.NoiseBounds
open NativeBias (uniform_average)
open NativeOrientation (unpacked shiftedMean rawMean maskedGap)
open NativeDisclosure (showBits restored)
open NativeWindow (Clean Shared Wide sample sample_size)
open OrientationBudget (rounds price ratio)
open ProjectionSize (marked reference Transfer Enough)

/-! ## Stopping a two-way protocol at a fixed budget -/

section

variable {X Y : Type} {a : ℕ} {F : X → Y → ℝ} {C : X → Y → ℕ}

/-- The two parties speak in any order. C records the cost on the actual
path. Sending one bit costs 1 from X and a from Y. -/
inductive Dialogue (a : ℕ) : (X → Y → ℝ) → (X → Y → ℕ) → Prop where
  | leaf (p : X → ℝ) (q : Y → ℝ) (hp : ∀ x, |p x| ≤ 1) (hq : ∀ y, |q y| ≤ 1) :
      Dialogue a (fun x y ↦ p x * q y) (fun _ _ ↦ 0)
  | left {F G C K} (t : X → Bool) (u : Dialogue a F C) (v : Dialogue a G K) :
      Dialogue a (fun x y ↦ if t x then F x y else G x y)
        (fun x y ↦ (if t x then C x y else K x y) + 1)
  | right {F G C K} (t : Y → Bool) (u : Dialogue a F C) (v : Dialogue a G K) :
      Dialogue a (fun x y ↦ if t y then F x y else G x y)
        (fun x y ↦ (if t y then C x y else K x y) + a)

theorem constant_tree (X Y : Type) (a b : ℕ) (r : ℝ) (hr : |r| ≤ 1) :
    NativeSparse.Tree a b (fun (_ : X) (_ : Y) ↦ r) := by
  convert NativeSparse.Tree.leaf (a := a) (b := b) (fun _ : X ↦ r) (fun _ : Y ↦ 1)
    (fun _ ↦ hr) (fun _ ↦ by simp) using 1
  funext x y
  exact (mul_one _).symm

theorem Dialogue.clip (h : Dialogue a F C) (b : ℕ) (r : ℝ) (hr : |r| ≤ 1) :
    NativeSparse.Tree a b (fun x y ↦ if C x y ≤ b then F x y else r) := by
  induction h generalizing b with
  | leaf p q hp hq =>
    simp only [Nat.zero_le,ite_true]
    exact .leaf p q hp hq
  | left t u v iu iv =>
    cases b with
    | zero =>
      have hm (j : ℕ) : ¬ j+1 ≤ 0 := by omega
      simp only [hm,ite_false]
      exact constant_tree X Y a 0 r hr
    | succ m =>
      convert NativeSparse.Tree.left t (iu m) (iv m) using 1
      funext x y
      cases ht : t x <;> simp [ht]
  | right t u v iu iv =>
    by_cases h : a ≤ b
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [add_comm a m]
      convert NativeSparse.Tree.right t (iu m) (iv m) using 1
      funext x y
      cases ht : t y <;> simp [ht]
    have hm (j : ℕ) : ¬ j+a ≤ b := by omega
    simp only [hm,ite_false]
    exact constant_tree X Y a b r hr

end

/-! ## The stopping error equals the probability of overspending -/

section

variable {I X Y : Type} [Fintype I]

noncomputable def stop (b : ℕ) (p : I → ℝ) (F : I → X → Y → ℝ) (C : I → X → Y → ℕ)
    (r : ℝ) (x : X) (y : Y) :=
  ∑ i, p i * (if C i x y ≤ b then F i x y else r)

noncomputable def excess (b : ℕ) (p : I → ℝ) (C : I → X → Y → ℕ) (x : X) (y : Y) :=
  ∑ i, p i * (if C i x y ≤ b then (0 : ℝ) else 1)

variable {a : ℕ} (b : ℕ) (p : I → ℝ) (F : I → X → Y → ℝ) (C : I → X → Y → ℕ)

theorem stop_random (hp : ∀ i, 0 ≤ p i) (hs : (∑ i, p i) = 1)
    (h : ∀ i, Dialogue a (F i) (C i)) (r : ℝ) (hr : |r| ≤ 1) :
    NativeSparse.Random a b (stop b p F C r) :=
  ⟨I, inferInstance, p, _, hp, hs, fun i ↦ (h i).clip b r hr, fun _ _ ↦ rfl⟩

theorem stop_le (hp : ∀ i, 0 ≤ p i) (x : X) (y : Y) (h : ∀ i, F i x y ∈ Set.Icc (0:ℝ) 1) :
    stop b p F C 0 x y ≤ (∑ i, p i * F i x y) ∧
    (∑ i, p i * F i x y) ≤ stop b p F C 1 x y := by
  constructor <;> refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hp _)
  · split
    · exact le_rfl
    exact (h i).1
  split
  · exact le_rfl
  exact (h i).2

theorem stop_sub (x : X) (y : Y) :
    stop b p F C 1 x y - stop b p F C 0 x y = excess b p C x y := by
  unfold stop excess
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : C i x y ≤ b <;> simp [hi]

end

/-! ## Security from a tail bound under independent orientations -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k

local notation "Family" => Bits (dimension k) → ViewObserver k

local notation "allBits" => (Finset.univ : Finset (Fin (dimension k)))
local notation "A" => OrientationBudget.price d k
local notation "Poly" => Polynomial ℕ

local notation "budget" => (A-2)*N
open NativeDisclosure (Families Bounded)

/-- The cost may exceed the budget on an exceptional set of orientations
and public coins. At each normalized key we measure its probability with
uniform independent orientations. -/
def Tail (F W : Family) (ε : ℝ) :=
  ∀ X : Obs, Clean k X → ∃ (I : Type) (_ : Fintype I) (p : I → ℝ)
      (J : I → Obs → Ks → ℝ) (C : I → Obs → Ks → ℕ),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∀ i, Dialogue A (J i) (C i)) ∧
    ∀ Y, Clean k Y → Shared k allBits Y X →
      (∀ t i, J i Y t ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ t, NativeBias.pay k F Y t = ∑ i, p i * J i Y t) ∧
      (𝔼 t, excess budget p C Y t) ≤ ε + 𝔼 t, NativeBias.pay k W Y t

theorem Tail.bracket {F W : Family} {ε : ℝ} (h : Tail k d F W ε) : Bracket k d F W ε := by
  intro X hx
  obtain ⟨I,hi,p,J,C,hp,hs,hJ,he⟩ := h X hx
  refine ⟨stop budget p J C 0,stop budget p J C 1,
    stop_random _ _ _ _ hp hs hJ 0 (by simp),stop_random _ _ _ _ hp hs hJ 1 (by simp),?_⟩
  intro Y hy ha
  obtain ⟨hb,hf,hu⟩ := he Y hy ha
  constructor
  · intro t
    rw [hf]
    exact stop_le _ _ _ _ hp _ _ (hb _)
  simpa only [stop_sub] using! hu

theorem tail_security (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Poly) (D : ∀ i, ViewObserver i) (hD : Small D P)
    (B : Poly) (W : Families) (hW : Bounded B W) (hR : Rare W)
    {η : ℕ → ℝ} (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (h : ∀ᶠ i in atTop, Tail i d (restored i (D i)) (W i) (η i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply bracket_security d hd hl P D hD B W hW hR hη
  filter_upwards [h] with i hi
  exact hi.bracket i d

def never : Families := fun _ _ _ ↦ pure false

theorem never_small : Bounded 0 never := by
  intro i t
  rw [Polynomial.eval_zero]
  refine ⟨Unit,inferInstance,fun _ ↦ 1,fun _ _ ↦ false,fun _ ↦ zero_le_one,
    by simp,fun _ ↦ Builds.constant _ false,?_⟩
  intro x
  simp [never]

theorem never_rare : Rare never := by
  have he {Z : Type} [Fintype Z] (μ : ProbComp Z) :
      score μ (fun _ ↦ pure false) = 0 := by
    simp [score]
  simp only [Rare,showBits,Function.comp_def,never,he,ENNReal.ofReal_zero]
  exact negligible_zero

theorem uniform_tail (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Poly) (D : ∀ i, ViewObserver i) (hD : Small D P)
    {η : ℕ → ℝ} (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (h : ∀ᶠ i in atTop, Tail i d (restored i (D i)) (never i) (η i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) :=
  tail_security d hd hl P D hD 0 never never_small never_rare hη h

end

end FormalProof4FHE.LWE.GSWOneCircular.OrientationResidual
