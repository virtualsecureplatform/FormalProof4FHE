import FormalProof4FHE.LWE.GSWOneCircularNativePreprocessSample

/-! # Accounting for exceptional restrictions on the shared formulas -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativePreprocess
open Prediction BooleanRestriction Filter
open scoped FormalProof4FHE ENNReal

section

variable {n t m L d a r u v b : ℕ}
local notation "RFn" => Bits n → ℝ
local notation "Draw" => (Bits n × Tape n (8*t) d) × (Bits u × Tape u (t^2) 1)

open NativeCube (Dual)
open NativeWord (Systems)
variable {l : ℕ}

/-- The formulas all use the same input. The second stage may
adapt its systems of polynomial equations to earlier answers. -/
def Prepared (m d l a b : ℕ) (f : RFn) :=
  ∃ (θ : Bits n → Bits l) (J : Bits l → ℝ), (∀ i, Formula m d (fun x ↦ θ x i)) ∧
    Systems a b J ∧ f = J ∘ θ

noncomputable def reject (r b : ℕ) (f : RFn) : ℝ := if Dual r (2^b) f then 0 else 1

theorem failure {f : RFn} (σ : Bits v → Bits n)
    {θ : Bits n → Bits l} {J : Bits l → ℝ} (h : Systems a b J) (he : f = J ∘ θ) :
    reject (a*r) (2*b) (f ∘ σ) ≤ ∑ i, miss (r+1) ((fun x ↦ θ x i) ∘ σ) := by
  by_cases hg : ∀ i, Short (r+1) ((fun x ↦ θ x i) ∘ σ)
  · have hd : Dual (a*r) (2^(2*b)) (f ∘ σ) := by
      rw [he]
      exact composed_bound (θ := θ ∘ σ) (fun i ↦ branch_degree (hg i) rfl) h
    rw [reject,ite_eq_left hd]
    exact Finset.sum_nonneg fun _ _ ↦ (miss_bounds _ _).1
  push Not at hg
  obtain ⟨i,hi⟩ := hg
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun i ↦ miss (r+1) ((fun x ↦ θ x i) ∘ σ))
    (fun _ _ ↦ (miss_bounds _ _).1) (Finset.mem_univ i))
  rw [miss,ite_eq_right hi]
  unfold reject
  split <;> norm_num

theorem failure_mean (hn : u ≤ n) (hu : v ≤ u) (ha : u * ((2*(8*t)+1)^d * t) ≤ n)
    (hb : v * ((2*(t^2)+1) * t) ≤ u) (ht : 2 ≤ t)
    {f : RFn} (hf : Prepared m d l a b f) (r : ℕ) :
    (𝔼 p : Draw, reject (a*r) (2*b) (f ∘ both d t hn hu p)) ≤
      l * fee m d t r u v := by
  obtain ⟨θ,J,hθ,hJ,he⟩ := hf
  refine (Finset.expect_le_expect (fun p _ ↦ failure (both d t hn hu p) hJ he)).trans ?_
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun i _ ↦ two_steps hn hu ha hb ht (hθ i) r).trans ?_
  simp

end

/-! ## Sandwiching arbitrary tables on exceptional restrictions -/

section

variable {n v q r b k w : ℕ} [NeZero q] {I : Type} [Fintype I] [Nonempty I]
local notation "Q" => ZMod q
local notation "Table" => (Fin n → ZMod q) → ZMod q → Bits n → ℝ
local notation "Fee" => (1/2:ℝ)^k
local notation "Space" => NativeCube.Room v (r+1) w b k
open NativeCube (Dual PullsBack)
open NativeBias (correlated independentMean)
open NativeWord (bottom bottom_rep)

noncomputable def trim (r b : ℕ) (σ : Bits v → Bits n) (J : Table)
    (c : ℝ) (T : Fin n → Q) (z : Q) (x : Bits n) : ℝ :=
  if Dual r (2^b) (J T z ∘ σ) then J T z x else c

theorem trimmed (hq : q = 2^w) {σ : Bits v → Bits n} (hs : PullsBack Q σ)
    (h : Space) (J : Table) {c : ℝ} (hc : |c| ≤ 1) :
    (𝔼 x, |correlated (bottom (r+1)) (trim r b σ J c) (σ x) -
      independentMean (trim r b σ J c) (σ x)|) ≤ Fee := by
  have hd (T z) : Dual r (2^b) (trim r b σ J c T z ∘ σ) := by
    change Dual r (2^b) (fun x ↦ trim r b σ J c T z (σ x))
    by_cases hg : Dual r (2^b) (J T z ∘ σ)
    · simp only [trim,ite_eq_left hg]
      exact hg
    simp only [trim,ite_eq_right hg]
    exact NativeCube.dual_mono (NativeCube.dual_constant hc) (one_le_pow₀ (by norm_num))
  apply le_of_pow_le_pow_left₀ (show (2:ℕ)^(r+1) ≠ 0 by positivity) (by positivity)
  have hm := NativeCube.absolute_comparison hs _ (bottom_rep (r+1)) (trim r b σ J c) hd
  rw [show Fintype.card Q = 2^w from (ZMod.card q).trans hq,Nat.cast_pow,Nat.cast_ofNat] at hm
  exact hm.trans (NativeCube.rate h)

theorem order (D : Q → Q) (J K : Table) (x : Bits n) (h : ∀ T z, J T z x ≤ K T z x) :
    correlated D J x ≤ correlated D K x ∧ independentMean J x ≤ independentMean K x :=
  ⟨Finset.expect_le_expect fun T _ ↦ Finset.expect_le_expect fun _ _ ↦ h T _,
    Finset.expect_le_expect fun T _ ↦ Finset.expect_le_expect fun z _ ↦ h T z⟩

omit [Nonempty I] in
theorem price (σ : I → Bits v → Bits n) (J : Table) {η : ℝ}
    (he : ∀ T z, (𝔼 i, reject r b (J T z ∘ σ i)) ≤ η) :
    (𝔼 i, 𝔼 x, (independentMean (trim r b (σ i) J 1) (σ i x) -
      independentMean (trim r b (σ i) J 0) (σ i x))) ≤ η := by
  simp only [independentMean,← Finset.expect_sub_distrib]
  rw [NativeBias.swap_pairs]
  refine Finset.expect_le Finset.univ_nonempty fun T _ ↦
    Finset.expect_le Finset.univ_nonempty fun z _ ↦ le_trans ?_ (he T z)
  apply Finset.expect_le_expect
  intro i _
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  unfold trim reject
  split <;> simp

theorem compare (hq : q = 2^w) {σ : I → Bits v → Bits n} (hu : NativeSlice.Uniform σ)
    (hs : ∀ i, PullsBack Q (σ i)) (h : Space) (J : Table) {η : ℝ}
    (hj : ∀ T z x, 0 ≤ J T z x ∧ J T z x ≤ 1)
    (he : ∀ T z, (𝔼 i, reject r b (J T z ∘ σ i)) ≤ η) :
    (𝔼 x, |correlated (bottom (r+1)) J x - independentMean J x|) ≤ Fee + Fee + η := by
  have ht (c : ℝ) (hc : |c| ≤ 1) :
      (𝔼 i, 𝔼 x, |correlated (bottom (r+1)) (trim r b (σ i) J c) (σ i x) -
        independentMean (trim r b (σ i) J c) (σ i x)|) ≤ Fee :=
    Finset.expect_le Finset.univ_nonempty fun i _ ↦ trimmed hq (hs i) h J hc
  rw [hu]
  refine le_trans ?_ (add_le_add (add_le_add (ht 0 (by norm_num))
    (ht 1 (by norm_num))) (price σ J he))
  simp only [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun i _ ↦ Finset.expect_le_expect fun x _ ↦ ?_
  have hl := order (bottom (r+1)) (trim r b (σ i) J 0) J (σ i x)
    (fun T z ↦ by unfold trim; split; exact le_rfl; exact (hj T z _).1)
  have hh := order (bottom (r+1)) J (trim r b (σ i) J 1) (σ i x)
    (fun T z ↦ by unfold trim; split; exact le_rfl; exact (hj T z _).2)
  exact NativeSlice.sandwich hl.1 hh.1 hl.2 hh.2

end

end FormalProof4FHE.LWE.GSWOneCircular.NativePreprocess
