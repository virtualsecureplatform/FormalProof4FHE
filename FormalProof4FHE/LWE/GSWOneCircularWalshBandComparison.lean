import FormalProof4FHE.LWE.GSWOneCircularWalshBandBounds

/-! # Omitting the two tails of the Walsh expansion -/

open scoped BigOperators Classical

namespace FormalProof4FHE.LWE.GSWOneCircular.WalshBand

open Prediction
open Parity (walsh combine)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice (coefficient inversion)
open WalshProduct

/-! ## Exponential decay outside the intermediate coefficient range -/

section

variable {G : Type} [AddCommGroup G] [Fintype G] {n r h b u : ℕ}
local notation "Dual" => AddChar G ℂ
local notation "Fn" => Bits n → ℝ
local notation "Rows" => Fin n → G

theorem large_rate (h : 64*(u+1) ≤ n/5) :
    cutoff n^2 * (3/4:ℝ)^n ≤ ((1/2:ℝ)^u)^4 := by
  have hm := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num) (show 5*(n/5) ≤ n by omega)
  refine (mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans ?_
  rw [cutoff,← pow_mul,mul_comm (n/5) 2,pow_mul,pow_mul,← mul_pow]
  refine (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (by omega : 64*u ≤ n/5)).trans ?_
  rw [pow_mul,← pow_mul (1/2:ℝ),mul_comm u 4,pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem small_rate (h : 64*(u+1) ≤ n/5) :
    (41/24:ℝ)^n / cutoff n^4 ≤ ((1/2:ℝ)^u)^2 := by
  have hm := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 41/24)
    (show n ≤ 4 + 5*(n/5) by omega)
  refine (div_le_div_of_nonneg_right hm (by positivity)).trans ?_
  rw [cutoff,pow_add,pow_mul,← pow_mul (2:ℝ),mul_comm (n/5) 4,pow_mul,mul_div_assoc,← div_pow]
  have he : (41/24:ℝ)^5 / 2^4 ≤ 1 := by norm_num
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by positivity) he h) (by positivity)).trans ?_
  rw [pow_mul]
  have ht : ((41/24:ℝ)^5 / 2^4)^64 ≤ (1/2)^4 := by norm_num
  refine (mul_le_mul (by norm_num : (41/24:ℝ)^4 ≤ 16)
    (pow_le_pow_left₀ (by positivity) ht _) (by positivity) (by norm_num)).trans ?_
  rw [pow_succ,← pow_mul,mul_comm 4 u,pow_mul]
  have hp : (1/2:ℝ)^u ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hq := pow_le_pow_of_le_one (by positivity) hp (show 2 ≤ 4 by decide)
  linarith

theorem big_mean (χ : Dual) (ho : 2 < addOrderOf χ) (ha : 64*(u+1) ≤ n/5)
    (F : (Rows) → Fn) (hf : ∀ T s, |F T s| ≤ 1) :
    (𝔼 T, ‖signal χ T (part (F T) (big (F T)))‖) ≤ (1/2:ℝ)^u := by
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  refine (NativeBias.fourth_mean _).trans ?_
  refine (Finset.expect_le_expect (fun T _ ↦ large_power χ T (F T) (hf T))).trans ?_
  rw [← Finset.mul_expect,fourth_mean χ ho]
  exact large_rate ha

theorem tiny_mean (χ : Dual) (ho : 2 < addOrderOf χ) (ha : 64*(u+1) ≤ n/5)
    (F : (Rows) → Fn) :
    (𝔼 T, ‖signal χ T (part (F T) (tiny (F T)))‖) ≤ (1/2:ℝ)^u := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  refine (NativeCube.mean_power 1 _).trans ?_
  refine (Finset.expect_le_expect (fun T _ ↦ small_power χ T (F T))).trans ?_
  rw [← Finset.expect_div]
  exact (div_le_div_of_nonneg_right (total_mean χ ho) (by positivity)).trans (small_rate ha)

end

/-! ## Retaining only the middle amplitudes in the projection comparison -/

section

variable {G : Type} [AddCommGroup G] [Fintype G] {n r h b u : ℕ}
local notation "Dual" => AddChar G ℂ
local notation "Fn" => Bits n → ℝ
local notation "Rows" => Fin n → G
local notation "Test" => (Fin n → G) → G → Bits n → ℝ

open NativeBias (correlated independentMean)

noncomputable def contrast (D : G → G) (J : Test) :=
  (𝔼 s, correlated D J s) - 𝔼 s, independentMean J s

noncomputable def middle (f : Fn) := part f (band f)

noncomputable def retained (J : Test) : Test := fun T z ↦ middle (J T z)

theorem contrast_sub (D : G → G) (J L : Test) :
    contrast D (J - L) = contrast D J - contrast D L := by
  simp only [contrast,correlated,independentMean,Pi.sub_apply,Finset.expect_sub_distrib]
  ring

omit [Fintype G] in
theorem outside (χ : Dual) (T : Rows) (f : Fn) :
    ‖signal χ T (f - middle f)‖ ≤
    ‖signal χ T (part f (tiny f))‖ + ‖signal χ T (part f (big f))‖ := by
  have he : f - middle f = part f (tiny f) + part f (big f) := by
    ext s
    simp only [Pi.sub_apply,middle,Pi.add_apply]
    linarith [partition f s]
  rw [he]
  simp only [signal,Pi.add_apply,Complex.ofReal_add,add_mul,Finset.expect_add_distrib]
  exact norm_add_le _ _

theorem tails {w : ℕ} (D : G → G) (hd : NativeCube.Representative h D)
    (hg : ∀ x : G, (2^w : ℕ) • x = 0) (J : Test)
    (hh : 2 ≤ 2^h) (ha : 64*(u+1) ≤ n/5) (hf : ∀ T z s, |J T z s| ≤ 1) :
    |contrast D J - contrast D (retained J)| ≤
      Fintype.card G * ((1/2:ℝ)^u + (1/2:ℝ)^u) := by
  rw [← contrast_sub]
  refine comparison D hd hg _ (by positivity) ?_
  intro χ ho
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty (fun z _ ↦ ?_)
  have hl := hh.trans_lt ho
  refine (Finset.expect_le_expect (fun T _ ↦ outside χ T (J T z))).trans ?_
  rw [Finset.expect_add_distrib]
  exact add_le_add (tiny_mean χ hl ha (fun T ↦ J T z))
    (big_mean χ hl ha (fun T ↦ J T z) (fun T ↦ hf T z))

/-- Only the frequencies in the intermediate band need to be
determined by the remaining coordinates. -/
def Fits (r : ℕ) (f : Fn) :=
  ∃ I : Finset (Fin n), r ≤ I.card ∧ Determines I (band f)

theorem band_power (χ : Dual) (T : Rows) (f : Fn) (hf : ∀ s, |f s| ≤ 1)
    (hr : Fits r f) (t : ℕ) : ‖signal χ T (middle f)‖^(2*t) ≤ envelope r t (χ ∘ T) := by
  obtain ⟨I,hi,he⟩ := hr
  have ha := cut_square χ T f hf (band f)
  simp only [factor_sq] at ha
  have hm := ha.trans (product_mass (χ ∘ T) (fun i ↦ χ.norm_apply (T i)) I _ he)
  rw [pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) hm _).trans (product_le _ I hi)

theorem fits_bound {w : ℕ} (D : G → G) (hd : NativeCube.Representative h D)
    (hg : ∀ x : G, (2^w : ℕ) • x = 0) (J : Test)
    (ht : (16*b)^2 ≤ 2^h) (hb : 0 < b) (hn : n ≤ b*r) (hr : u*2^(h+1) ≤ r)
    (hf : ∀ T z s, |J T z s| ≤ 1) (hi : ∀ T z, Fits r (J T z)) :
    |contrast D (retained J)| ≤ Fintype.card G * (1/2:ℝ)^u := by
  refine comparison D hd hg _ (by positivity) ?_
  intro χ ho
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty (fun z _ ↦ ?_)
  refine from_power hr ((NativeCube.mean_power _ _).trans ?_)
  refine le_trans ?_ (envelope_mean χ ho ht hb hn)
  apply Finset.expect_le_expect
  intro T _
  rw [pow_succ']
  exact band_power χ T _ (hf T z) (hi T z) _

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshBand
