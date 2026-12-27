import FormalProof4FHE.LWE.GSWOneCircularExactMomentInjection

/-! # Adaptive queries to any of several encodings -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ExactMoment
open Prediction NativeLevel NativeMoment
open NativeCube (Balanced)
open LeftoverHash (binarySubsetSum)

section

variable {n a k b g u t : ℕ} {δ : ℝ}
variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Rows" => Fin n → G
local notation "K" => (Fintype.card G : ℝ)
local notation "M" => 2^(2*t)

variable {I : Type} [Fintype I]
local notation "Fn" => Bits n → ℝ
local notation "Count" => (Fintype.card I : ℝ)
local notation "Code" => I → Equiv.Perm (Bits n)

theorem vary_inj (S : Free n u) (s : Bits n) : Function.Injective (vary S s) := by
  intro x y h
  funext i
  have he := congrFun h (positions S i)
  simp only [vary,Parity.combine,BooleanRestriction.spread_at] at he
  cases s (positions S i) <;> simpa using he

theorem per_table (ht : 0 < t) (D : Code) (J F : Fn)
    (h : ∃ i, Readable u (J ∘ D i)) :
    (𝔼 s, F s * J s) ^ M ≤
      ∑ i, ∑ S : Free n u, 𝔼 s, (𝔼 x, F (D i (vary S s x))) ^ M := by
  obtain ⟨i,hi⟩ := h
  rw [← Fintype.expect_equiv (D i) (fun s ↦ F (D i s) * J (D i s))
    (fun s ↦ F s * J s) (fun _ ↦ rfl)]
  refine (leaf_bound t ht hi (F ∘ D i)).trans ?_
  apply Finset.single_le_sum (f := fun j ↦ ∑ S : Free n u,
    𝔼 s, (𝔼 x, F (D j (vary S s x))) ^ M) _ (Finset.mem_univ i)
  exact fun j _ ↦ Finset.sum_nonneg fun S _ ↦ Finset.expect_nonneg fun s _ ↦
    by rw [← abs_power _ _ ht]; positivity

theorem adaptive (ht : 0 < t) (hr : (16*2^(a+10))^2 ≤ M) (hG : Covers (2*t) G)
    (D : Code) (J : (Rows) → Fn) (h : ∀ T, ∃ i, Readable u (J T ∘ D i))
    (f : Bits n → G → ℝ) (hf : ∀ x z, |f x z| ≤ 1)
    (hb : ∀ x, Balanced (2*t) (f x)) :
    (𝔼 T : Rows, 𝔼 s, f s (-binarySubsetSum T s) * J T s) ^ M ≤
      Count * ((n.choose u : ℝ) * (K^(M-1) * (1/(2:ℝ)^a)^u)) := by
  refine (NativeCube.mean_power _ _).trans ((Finset.expect_le_expect fun T _ ↦
    per_table ht D (J T) (fun s ↦ f s (-binarySubsetSum T s)) (h T)).trans ?_)
  simp only [Finset.expect_sum_comm]
  calc
    _ ≤ ∑ _ : I, ∑ _ : Free n u, K^(M-1) * (1/(2:ℝ)^a)^u := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro S _
      rw [Finset.expect_comm]
      exact Finset.expect_le Finset.univ_nonempty fun s _ ↦
        injection hr hG ((D i).injective.comp (vary_inj S s))
          (fun x ↦ f (D i (vary S s x))) (fun _ ↦ hf _) (fun _ ↦ hb _)
    _ = _ := by rw [Finset.sum_const,Finset.sum_const,Finset.card_univ,
      Finset.card_univ,free_card,nsmul_eq_mul,nsmul_eq_mul]

theorem pass (ht : 0 < t) (hr : (16*2^(a+10))^2 ≤ M) (hG : Covers (2*t) G)
    (hg : Fintype.card G = 2^g) (D : Code)
    (hc : Fintype.card I * n.choose u ≤ 2^b)
    (hp : b + M * (2*g+k) ≤ a*u)
    (J : (Rows) → Fn) (h : ∀ T, ∃ i, Readable u (J T ∘ D i)) :
    NativeRows.Pass (2*t) k J := by
  intro f hf hb
  apply le_of_pow_le_pow_left₀ (by positivity : (M : ℕ) ≠ 0) (by positivity)
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (adaptive ht hr hG D J h f hf hb)
    (by positivity : 0 ≤ K^M)).trans ?_
  rw [hg,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc Count]
  have hv : Count * (n.choose u : ℝ) ≤ 2^b := by exact_mod_cast hc
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv
    (by positivity)) (by positivity)) ?_
  simpa only [pow_zero] using NativeSparse.small_bound (b := b) (c := 0)
    (n := u) (a := a) (g := g) (k := k) (m := M) (by simpa using hp)

theorem cover (ha : 6*n ≤ 2^a*u) (hI : Fintype.card I ≤ 2^b) :
    Fintype.card I * n.choose u ≤ 2^(b + (a-1)*u) := by
  have ht : (2:ℝ)^a / 2 ≤ 2^(a-1) := by
    rw [div_le_iff₀ (by norm_num),← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hx := (NativeMoment.choose_bound ha).trans (pow_le_pow_left₀ (by positivity) ht u)
  rw [pow_add,pow_mul]
  exact Nat.mul_le_mul hI (by exact_mod_cast hx)

theorem room (ha : 0 < a) (hu : 6*n ≤ 2^a*u)
    (hI : Fintype.card I ≤ 2^b) (hb : b + M*(2*g+k) ≤ u)
    (ht : 0 < t) (hr : (16*2^(a+10))^2 ≤ M) (hG : Covers (2*t) G)
    (hg : Fintype.card G = 2^g)
    (D : Code) (J : (Rows) → Fn) (h : ∀ T, ∃ i, Readable u (J T ∘ D i)) :
    NativeRows.Pass (2*t) k J := by
  refine pass ht hr hG hg D (cover hu hI) ?_ J h
  rw [Nat.sub_mul,one_mul]
  have he : u ≤ a*u := Nat.le_mul_of_pos_left _ ha
  omega

end

end FormalProof4FHE.LWE.GSWOneCircular.ExactMoment
