import FormalProof4FHE.LWE.GSWOneCircularNativePreprocessTree

/-! # Two restrictions before substitution into binary polynomials -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativePreprocess
open Prediction BooleanRestriction Filter
open scoped FormalProof4FHE ENNReal

section

variable {n t m L d a r u v b : ℕ}
local notation "Fn" => Bits n → Bool
local notation "First" => Bits n × Tape n (8*t) d
local notation "Second" => Bits u × Tape u (t^2) 1
local notation "Draw" => (Bits n × Tape n (8*t) d) × (Bits u × Tape u (t^2) 1)
local notation "small" => (1/2:ℝ)^t

open NativeSlice (Uniform)
open NativeCube (PullsBack)

/-- First simplify a bounded-depth formula to a short tree. Then
reduce its remaining query depth using a second restriction. -/
noncomputable def both (d t : ℕ) (hn : u ≤ n) (hu : v ≤ u)
    (p : (Bits n × Tape n (8*t) d) × (Bits u × Tape u (t^2) 1)) : Bits v → Bits n :=
  sample hn p.1 ∘ sample hu p.2

theorem uniform (d t : ℕ) (hn : u ≤ n) (hu : v ≤ u) :
    Uniform (both d t hn hu) := by
  intro F
  rw [← Finset.univ_product_univ,Finset.expect_product,sample_uniform (L := 8*t) (d := d) hn F]
  apply Finset.expect_congr rfl
  intro p _
  exact sample_uniform (L := t^2) (d := 1) hu (fun x ↦ F (sample hn p x))

theorem lift (G : Type) [AddCommGroup G] (hn : u ≤ n) (hu : v ≤ u) (p : Draw) :
    PullsBack G (both d t hn hu p) := by
  intro T
  obtain ⟨V,c,h⟩ := sample_lift G hu p.2 T
  obtain ⟨U,e,g⟩ := sample_lift G hn p.1 V
  exact ⟨U,c+e,fun x ↦ by rw [both,Function.comp_apply,g,h,add_assoc]⟩

theorem second (hu : v ≤ u) (hb : v * ((2*(t^2)+1) * t) ≤ u) (ht : 2 ≤ t)
    {f : Bits u → Bool} (hf : Short t f) (r : ℕ) :
    (𝔼 p : Second, miss (r+1) (f ∘ sample hu p)) ≤ (1/(t:ℝ))^r + v * small := by
  have hl : 0 < t^2 := pow_pos (by omega) _
  rw [← Finset.univ_product_univ,Finset.expect_product]
  apply Finset.expect_le Finset.univ_nonempty
  intro s _
  refine le_trans (Finset.expect_le_expect (fun ρ _ ↦ sample_miss hu f s ρ)) ?_
  rw [Finset.expect_add_distrib]
  refine add_le_add ?_ (enough_frequent (by simpa only [pow_one] using hb))
  rw [mean_cons]
  apply Finset.expect_le Finset.univ_nonempty
  intro τ _
  have he := short_mean hl (hf.pull (xor_wiring s)) r
  rw [Nat.cast_pow,show (t:ℝ)/(t:ℝ)^2 = 1/t by
    have : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
    field_simp] at he
  simpa only [cascade,Fin.cons_zero,Function.id_comp] using! he

noncomputable def fee (m d t r u v : ℕ) :=
  ((m:ℝ)+1)^d * (1/2:ℝ)^t + u * (1/2:ℝ)^t + ((1/(t:ℝ))^r + v * (1/2:ℝ)^t)

theorem two_steps (hn : u ≤ n) (hu : v ≤ u) (ha : u * ((2*(8*t)+1)^d * t) ≤ n)
    (hb : v * ((2*(t^2)+1) * t) ≤ u) (ht : 2 ≤ t)
    {f : Fn} (hf : Formula m d f) (r : ℕ) :
    (𝔼 p : Draw, miss (r+1) (f ∘ both d t hn hu p)) ≤ fee m d t r u v := by
  rw [← Finset.univ_product_univ,Finset.expect_product]
  have hx := sample_short hn ha (by omega) le_rfl ht hf
  refine le_trans ?_ (add_le_add hx le_rfl)
  rw [← Finset.expect_const (ι := First) Finset.univ_nonempty
    ((1/(t:ℝ))^r + v * small),← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro p _
  by_cases h : Short t (f ∘ sample hn p)
  · rw [show miss t (f ∘ sample hn p) = 0 by simp [miss,h],zero_add]
    exact second hu hb ht h r
  rw [show miss t (f ∘ sample hn p) = 1 by simp [miss,h]]
  exact (Finset.expect_le Finset.univ_nonempty fun _ _ ↦
    (miss_bounds _ _).2).trans (le_add_of_nonneg_right (by positivity))

end

/-! ## Substituting a short decision tree into a polynomial -/

section

variable {n t m L d a r u v b : ℕ}
local notation "Fn" => Bits n → Bool

open NativeCube (Degree Dual raise_degree)
open NativeWord (Systems Equations)

theorem degree_mono {f : Fn} (h : Degree r f) (hu : r ≤ u) : Degree u f := by
  induction hu with
  | refl => exact h
  | step _ ih => exact raise_degree ih

theorem product {f g : Fn} (h : Degree r f) (hg : Degree t g) :
    Degree (r+t) (fun x ↦ f x && g x) := by
  induction h with
  | constant r z =>
    cases z
    · simp only [Bool.false_and]
      exact .constant _ _
    simp only [Bool.true_and]
    exact degree_mono hg (Nat.le_add_left _ _)
  | @add r f k _ _ ih ik =>
    convert Degree.add ih ik using 1
    funext x
    dsimp only
    cases f x <;> cases k x <;> cases g x <;> rfl
  | @mul r i f _ ih =>
    rw [Nat.succ_add]
    simpa only [Bool.and_assoc] using Degree.mul i ih

theorem branch_degree {f : Fn} (h : Short t f) (ht : t = r+1) : Degree r f := by
  induction h generalizing r with
  | leaf => exact .constant _ _
  | @branch t i f g hf hg ih ig =>
    cases r with
    | zero =>
      have : t = 0 := by omega
      subst t
      cases hf
    | succ r =>
      have he : t = r+1 := by omega
      have hu := ih he
      have hv := ig he
      convert Degree.add (raise_degree hv) (.mul i (.add hu hv)) using 1
      funext x
      cases x i <;> cases f x <;> cases g x <;> rfl

theorem compose {θ : Bits n → Bits m} (ht : ∀ i, Degree r (fun x ↦ θ x i))
    {p : Bits m → Bool} (hp : Degree a p) : Degree (a*r) (p ∘ θ) := by
  induction hp with
  | constant => exact .constant _ _
  | add _ _ ih ig => exact .add ih ig
  | @mul a i f _ ih =>
    rw [Nat.succ_mul,add_comm]
    exact product (ht i) ih

theorem restrict {θ : Bits n → Bits m} (ht : ∀ i, Degree r (fun x ↦ θ x i))
    {p : Bits m → Bool} (hp : Equations a p) : Equations (a*r) (p ∘ θ) := by
  induction hp with
  | single h => exact .single (compose ht h)
  | pair _ _ ih ig => exact .pair ih ig

theorem composed {θ : Bits n → Bits m} (ht : ∀ i, Degree r (fun x ↦ θ x i))
    {J : Bits m → ℝ} (h : Systems a b J) : Systems (a*r) b (J ∘ θ) := by
  induction h with
  | leaf _ _ ha => exact .leaf _ _ ha
  | query hp _ _ ih ig => exact .query (restrict ht hp) ih ig
  | random μ f _ ih => exact .random μ (fun i ↦ f i ∘ θ) ih

theorem composed_bound {θ : Bits n → Bits m} (ht : ∀ i, Degree r (fun x ↦ θ x i))
    {J : Bits m → ℝ} (h : Systems a b J) : Dual (a*r) (2^(2*b)) (J ∘ θ) :=
  NativeWord.systems_bound (composed ht h) (θ := id) (fun i ↦ .bit i id)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativePreprocess
