import FormalProof4FHE.LWE.GSWOneCircularNativeCodeEnergy

/-! # A common space for responses on short query paths -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeCode
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy
open NativeHints
open NativeAux

section

open BooleanRestriction (Short bitValue Average)
variable {u t : ℕ}
local notation "Base" => Bits u
local notation "Fn" => Bits u → ℝ

abbrev ChoiceAt (u : ℕ) := Option (Fin u × Bool)
abbrev Path (u t : ℕ) := Fin t → ChoiceAt u

def step (j : ChoiceAt u) (x : Base) : ℝ :=
  match j with
  | none => 1
  | some (i,b) => if x i = b then 1 else 0

def evalPath (p : Path u t) (x : Base) : ℝ := ∏ i, step (p i) x

def Expanded (t : ℕ) (f : Fn) :=
  ∃ c : Path u t → ℝ, ∀ x, f x = ∑ p, c p * evalPath p x

theorem path_card : Fintype.card (Path u t) = (2*u+1)^t := by
  simp [Path,ChoiceAt,mul_comm]

theorem constant (a : ℝ) : Expanded t (fun _ : Base ↦ a) := by
  let y := fun _ : Fin t ↦ (none : ChoiceAt u)
  exact ⟨fun p ↦ if p = y then a else 0,fun x ↦ by simp [ite_mul,y,evalPath,step]⟩

theorem blend {I : Type} [Fintype I] (q : I → ℝ) (f : I → Fn)
    (h : ∀ i, Expanded t (f i)) : Expanded t (fun x ↦ ∑ i, q i * f i x) := by
  choose c hc using h
  refine ⟨fun p ↦ ∑ i, q i * c i p, fun x ↦ ?_⟩
  simp only [hc,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem plus {f g : Fn} (hf : Expanded t f) (hg : Expanded t g) :
    Expanded t (fun x ↦ f x + g x) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨fun p ↦ a p + b p,fun x ↦ by simp [ha,hb,add_mul,Finset.sum_add_distrib]⟩

theorem gate (i : Fin u) (b : Bool) {f : Fn} (hf : Expanded t f) :
    Expanded (t+1) (fun x ↦ if x i = b then f x else 0) := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨fun p ↦ if p 0 = some (i,b) then a (Fin.tail p) else 0, fun x ↦ ?_⟩
  let e := Fin.consEquiv (fun _ : Fin (t+1) ↦ ChoiceAt u)
  rw [← e.sum_comp,Fintype.sum_prod_type]
  have he (j : ChoiceAt u) (p : Path u t) : evalPath (e (j,p)) x = step j x * evalPath p x := by
    simp [evalPath,e,Fin.prod_univ_succ]
  simp only [he]
  by_cases h : x i = b <;> simp [e,ite_mul,step,h,ha]
  apply Finset.sum_congr rfl
  intro p _
  rw [show Fin.tail ((Fin.consEquiv (fun _ : Fin (t+1) ↦ ChoiceAt u)) (some (i,b),p)) = p by
    exact Fin.tail_cons _ _]

theorem expanded_short {f : Bits u → Bool} (h : Short t f) :
    Expanded t (bitValue ∘ f) := by
  induction h with
  | leaf => exact constant _
  | branch i _ _ ih jh =>
    convert plus (gate i true ih) (gate i false jh) using 1
    funext x
    cases hx : x i <;> simp [hx]

theorem expanded_rank {X : Type} (F : X → Fn) (h : ∀ x, Expanded t (F x)) :
    (Matrix.of F).rank ≤ (2*u+1)^t := by
  choose c hc using h
  exact (NativeProtocol.factor_rank F c evalPath hc).trans_eq path_card

end

/-! ## Approximating every row in the same space of tree responses -/

section

open BooleanRestriction (Average Short bitValue value_abs Tape sample clamp
  clamp_gap clamp_between sample_short)
variable {n u t m L d : ℕ}
local notation "Draw" => Bits n × Tape n L d
local notation "small" => (1/2:ℝ)^t

theorem expanded_clamp (f : Bits n → Bool) (σ : Bits u → Bits n) (a : ℝ) :
    Expanded t (clamp t f σ a ∘ σ) := by
  change Expanded t (fun x ↦ clamp t f σ a (σ x))
  by_cases h : Short t (f ∘ σ)
  · simp only [clamp,h,ite_true]
    exact expanded_short h
  · simp only [clamp,h,ite_false]
    exact constant a

theorem clamp_abs (f : Bits n → Bool) (σ : Bits u → Bits n) {a : ℝ}
    (ha : |a| ≤ 1) (s : Bits n) : |clamp t f σ a s| ≤ 1 := by
  unfold clamp
  split
  · exact value_abs _
  · exact ha

theorem expand_mixture {P I : Type} [Fintype P] [Fintype I]
    (σ : P → Bits u → Bits n) (q : I → ℝ) (f : I → Bits n → Bool)
    (hq : ∀ i, 0 ≤ q i) (hs : (∑ i, q i) = 1) {δ : ℝ}
    (hf : ∀ i, (𝔼 p, BooleanRestriction.miss t (f i ∘ σ p)) ≤ δ)
    {A : Bits n → ℝ} (he : ∀ s, A s = ∑ i, q i * bitValue (f i s)) :
    ∃ F : ℝ → P → Bits u → ℝ,
      (∀ a p, Expanded t (F a p)) ∧
      (∀ a, |a| ≤ 1 → ∀ p x, |F a p x| ≤ 1) ∧
      (∀ p x, F 0 p x ≤ A (σ p x) ∧ A (σ p x) ≤ F 1 p x) ∧
      ∀ x, (𝔼 p, (F 1 p x - F 0 p x)) ≤ δ := by
  refine ⟨fun a p x ↦ ∑ i, q i * clamp t (f i) (σ p) a (σ p x),?_,?_,?_,?_⟩
  · intro a p
    exact blend q (fun i ↦ clamp t (f i) (σ p) a ∘ σ p)
      (fun _ ↦ expanded_clamp _ _ _)
  · intro a ha p x
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hs.le)
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul,abs_of_nonneg (hq i)]
    exact mul_le_of_le_one_right (hq i) (clamp_abs _ _ ha _)
  · intro p x
    rw [he]
    exact ⟨Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (clamp_between _ _ _ _).1 (hq i),
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (clamp_between _ _ _ _).2 (hq i)⟩
  · intro x
    simp only [← Finset.sum_sub_distrib,← mul_sub,clamp_gap,Finset.expect_sum_comm,
      ← Finset.mul_expect]
    refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ mul_le_mul_of_nonneg_left
      (hf i) (hq i))).trans ?_
    rw [← Finset.sum_mul,hs,one_mul]

theorem expansion {A : Bits n → ℝ} (hA : Average m d A)
    (hn : u ≤ n) (hr : u * ((2*L+1)^d * t) ≤ n)
    (hl : 0 < L) (hw : 8 * t ≤ L) (ht : 2 ≤ t) :
    ∃ F : ℝ → (Draw) → Bits u → ℝ,
      (∀ a p, Expanded t (F a p)) ∧
      (∀ a, |a| ≤ 1 → ∀ p x, |F a p x| ≤ 1) ∧
      (∀ p x, F 0 p x ≤ A (sample hn p x) ∧ A (sample hn p x) ≤ F 1 p x) ∧
      ∀ x, (𝔼 p, (F 1 p x - F 0 p x)) ≤ ((m:ℝ)+1)^d * small + u * small := by
  obtain ⟨I,hI,q,f,hq,hs,hf,he⟩ := hA
  exact expand_mixture (sample hn) q f hq hs
    (fun i ↦ sample_short hn hr hl hw ht (hf i)) he

theorem sample_inj (hn : u ≤ n) (p : Draw) : Function.Injective (sample hn p) := by
  intro x y e
  have he := (Parity.flipBy p.1).injective e
  funext i
  obtain ⟨j,hj⟩ := BooleanRestriction.draw_systematic hn p.2 i
  exact (hj x).symm.trans ((congrFun he j).trans (hj y))

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeCode
