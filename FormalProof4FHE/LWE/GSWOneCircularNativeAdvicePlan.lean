import FormalProof4FHE.LWE.GSWOneCircularNativeMomentSecurity

/-! # Selecting a response after adaptive queries -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeAdvice
open Prediction NativeMoment
open NativeCube (mean_power)
open NativeBias (sampleAt)

section

variable {n u a b : ℕ} {I : Type} [Fintype I] {X : Type}
local notation "Fn" => Bits n → ℝ
local notation "Tests" => X → Bits n → ℝ
local notation "Label" => Free n u × I

/-- The selected response and the free set can depend on any bits read
along the branch. All coordinates, including the free bits, are then
available to the selected response. -/
def Plan (u : ℕ) (V : I → Fn) (F : Fn) :=
  ∃ L : Bits n → Free n u × I, ∀ s,
    (∀ y, (∀ j ∉ (L s).1.val, y j = s j) → L y = L s) ∧ F s = V (L s).2 s

def Menu (u b : ℕ) (F : Tests) :=
  ∃ (I : Type) (_ : Fintype I) (V : I → Bits n → ℝ),
    Fintype.card I ≤ 2^b ∧ (∀ i s, |V i s| ≤ 1) ∧ ∀ x, Plan u V (F x)

def Mixed (u b : ℕ) (F : Tests) :=
  ∃ (R : Type) (_ : Fintype R) (p : R → ℝ) (B : R → Tests),
    (∀ r, 0 ≤ p r) ∧ (∑ r, p r) = 1 ∧ (∀ r, Menu u b (B r)) ∧
    ∀ x s, F x s = ∑ r, p r * B r x s

theorem Menu.mixed {F : Tests} (h : Menu u b F) : Mixed u b F :=
  ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ F,fun _ ↦ zero_le_one,by simp,fun _ ↦ h,by simp⟩

omit [Fintype I] in
theorem fixed_plan (V : I → Fn) (i : I) : Plan n V (V i) := by
  let S : Free n n := ⟨Finset.univ,by simp⟩
  exact ⟨fun _ ↦ (S,i),fun _ ↦ ⟨fun _ _ ↦ rfl,rfl⟩⟩

theorem menu_of_summary {F : Tests} (L : X → I) (V : I → Fn)
    (hc : Fintype.card I ≤ 2^b) (hb : ∀ i s, |V i s| ≤ 1)
    (he : ∀ x s, F x s = V (L x) s) : Menu n b F := by
  refine ⟨I,inferInstance,V,hc,hb,fun x ↦ ?_⟩
  rw [show F x = V (L x) from funext (he x)]
  exact fixed_plan V _

omit [Fintype I] in
theorem average_plan {V : I → Fn} {F : Fn} (h : Plan u V F) (W : Fn) :
    ∃ L : Bits n → Label, (𝔼 s, W s * F s) =
      𝔼 s, 𝔼 x : Bits u, W (vary (L s).1 s x) * V (L s).2 (vary (L s).1 s x) := by
  obtain ⟨L,hl⟩ := h
  refine ⟨L,?_⟩
  have he (x : Bits u) : (𝔼 s, W s * F s) =
      𝔼 s, W (vary (L s).1 s x) * V (L s).2 (vary (L s).1 s x) := by
    let p := fun s ↦ vary (L s).1 s x
    have hp (s) : L (p s) = L s := (hl s).1 _ (unchanged _ _ _)
    have hi : Function.Involutive p := by
      intro s
      change vary (L (p s)).1 (p s) x = _
      rw [hp]
      funext j
      simp [p,vary,Parity.combine]
    symm
    apply Fintype.expect_equiv hi.toPerm
    intro s
    change _ = W (p s) * F (p s)
    rw [(hl _).2,hp]
  rw [Finset.expect_comm]
  simp only [← he,Finset.expect_const Finset.univ_nonempty]

theorem plan_bound (a : ℕ) (ha : 0 < a) {V : I → Fn} {F : Fn} (h : Plan u V F)
    (W : Fn) :
    (𝔼 s, W s * F s) ^ (2^(2*a)) ≤ ∑ q : Label, 𝔼 s,
      (𝔼 x, W (vary q.1 s x) * V q.2 (vary q.1 s x)) ^ (2^(2*a)) := by
  obtain ⟨L,he⟩ := average_plan h W
  rw [he,← Finset.expect_sum_comm]
  refine (mean_power _ _).trans (Finset.expect_le_expect (fun s _ ↦ ?_))
  exact Finset.single_le_sum
    (f := fun q : Label ↦ (𝔼 x, W (vary q.1 s x) * V q.2 (vary q.1 s x)) ^ (2^(2*a)))
    (fun i _ ↦ by rw [← abs_power _ a ha]; positivity) (Finset.mem_univ (L s))

end

/-! ## High moments with a list of possible final responses -/

section

variable {n u a b : ℕ} {I : Type} [Fintype I] {X : Type}
local notation "Fn" => Bits n → ℝ
local notation "Tests" => X → Bits n → ℝ

variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Rows" => Fin n → G
local notation "K" => (Fintype.card G : ℝ)
open NativeCube (Representative deviation_balanced)
open NativeBias (deviation correlated independentMean deviation_bound)

theorem adaptive (a : ℕ) (ha : 0 < a) (hG : Covers (2*a) G)
    (f : G → ℝ) (hf : ∀ z, |f z| ≤ 1) (hb : NativeCube.Balanced (2*a) f)
    (W : Fn) (hw : ∀ s, |W s| ≤ 1)
    (Y : (Rows) → G → X) (F : Tests) (h : Menu u b F) :
    (𝔼 T, 𝔼 z, 𝔼 s, sampleAt f T z s * W s * F (Y T z) s)^(2^(2*a)) ≤
      ((n.choose u : ℝ)*2^b) * (K^(2^(2*a)-1) * (1/(2:ℝ)^a)^u) := by
  obtain ⟨R,hR,V,hc,hv,hl⟩ := h
  refine (mean_power _ _).trans (le_trans (Finset.expect_le_expect fun T _ ↦
    (mean_power _ _).trans (Finset.expect_le_expect fun z _ ↦
      plan_bound a ha (hl (Y T z)) (fun s ↦ sampleAt f T z s * W s))) ?_)
  simp only [Finset.expect_sum_comm]
  calc
    _ ≤ ∑ _ : Free n u × R, K^(2^(2*a)-1) * (1/(2:ℝ)^a)^u := by
      apply Finset.sum_le_sum
      intro q _
      conv_lhs => arg 2; ext T; rw [Finset.expect_comm]
      rw [Finset.expect_comm]
      apply Finset.expect_le Finset.univ_nonempty
      intro s _
      simp only [mul_assoc]
      apply restricted a ha hG (lift_vary G q.1 s) f hf hb (fun r ↦ W r * V q.2 r)
      intro r
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hv _ _)).trans (hw _)
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,free_card,nsmul_eq_mul,Nat.cast_mul]
      have hu : (Fintype.card R : ℝ) ≤ 2^b := by exact_mod_cast hc
      gcongr

theorem compare (a : ℕ) (ha : 0 < a) (hG : Covers (2*a) G)
    (D : G → G) (hD : Representative (2*a) D)
    (Y : (Rows) → G → X) (F : Tests) (h : Menu u b F) :
    (𝔼 s, |correlated D (fun T z ↦ F (Y T z)) s -
      independentMean (fun T z ↦ F (Y T z)) s|)^(2^(2*a)) ≤
      K^(2^(2*a)) * (((n.choose u : ℝ)*2^b) * (K^(2^(2*a)-1) * (1/(2:ℝ)^a)^u)) := by
  obtain ⟨W,hw,he⟩ := integrate_sign D (fun T z ↦ F (Y T z))
  rw [he,mul_pow]
  exact mul_le_mul_of_nonneg_left
    (adaptive a ha hG _ (deviation_bound D) (deviation_balanced D hD) W hw Y F h) (by positivity)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeAdvice
