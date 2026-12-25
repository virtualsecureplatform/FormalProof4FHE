module
public import FormalProof4FHE.TFHE.PBSFringeWideACSym
public import FormalProof4FHE.TFHE.PBSFringeWideCertLoop
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.FringeWide
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
set_option exponentiation.threshold 40000

/-!
# Arbitrary-shift `Fine4G`/`Fine6G`, Case 5 (`r = 2 + loop`), `r = 3 + loop`, and full LF ceiling

Proves:
1. Arbitrary-shift `Fine4G` (`≤ 1 / 2^3311`) and `Fine6G` (`≤ 1 / 2^3504`) for `sample` and `id`.
2. `lfFactor_le_l2` (`B = √(1/2)`) and generalized 2-exposure `blur_cs_double_gen`.
3. Multi-digit time-domain induction connecting `sym84_0..7` and `sym162_0..7` (`PBSFringeWideCertLoop`)
   to exact `Sym^4` (`r = 2 + loop`) and `Sym^2` (`r = 3 + loop`) Walsh moments.
4. `branch_case5` (`r = 2 + loop`, `≤ 2^20 * √((qrt (1/2))^(5516 - w.card) * (235/100)^394)`)
   and `branch_r3_loop` (`r = 3 + loop`, `≤ 2^20 * √((√(1/2))^(5516 - w.card) * (√40)^394)`).
5. Full 7-category Hockey-Stick LF telescoping potential `lfWidePotential_le_eight`
   (`≤ 8 * (1 / 2^e)` for `35 ≤ e` and `b + 8 * e ≤ 3368`).
-/

/-! ## Section 1: Arbitrary-shift `Fine4G` (`≤ 1/2^3311`) and `Fine6G` (`≤ 1/2^3504`) -/

theorem conv_even_le_zero {β : Type*} [Fintype β] [DecidableEq β] (m : ℕ)
    (f : (β → ZMod 2) → ℝ) (L : β → ZMod 2) :
    (∑ z : Fin (2 * m) → (β → ZMod 2), flag ((∑ j : Fin (2 * m), z j) = L) * ∏ j : Fin (2 * m), f (z j)) ≤
      (∑ z : Fin (2 * m) → (β → ZMod 2), flag ((∑ j : Fin (2 * m), z j) = 0) * ∏ j : Fin (2 * m), f (z j)) := by
  rw [conv_eq_fourier (2 * m) f L, conv_eq_fourier (2 * m) f 0]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => ?_) (by positivity)
  rw [chi_zero_right, mul_one]
  have hnn : 0 ≤ (∑ z0 : β → ZMod 2, f z0 * chi ξ z0) ^ (2 * m) := by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
  have hchi : chi ξ L ≤ 1 := by
    refine (le_abs_self _).trans ?_; rw [chi_abs]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hchi hnn

theorem area4_le_G4Space_any (x z : Space) (L : Marks) : areaK 4 x z L ≤ G4Space (z - x) := by
  refine le_min (Finset.expect_le Finset.univ_nonempty fun _ _ => by unfold flag; split <;> norm_num) ?_
  refine (areaK_le_convK 4 x z L).trans ?_
  refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (flag_nonneg _) (Finset.prod_nonneg fun _ _ => μExact_nonneg _ _ _)) fun i _ => ?_
  simpa only [conv4Raw, Pi.sub_apply] using
    conv_even_le_zero 2 (μExact (qDiff (z i - x i)) (rDiff (z i - x i))) (flatMarks L i)

theorem area6_le_G6Space_any (x z : Space) (L : Marks) : areaK 6 x z L ≤ G6Space (z - x) := by
  refine le_min (Finset.expect_le Finset.univ_nonempty fun _ _ => by unfold flag; split <;> norm_num) ?_
  refine (areaK_le_convK 6 x z L).trans ?_
  refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (flag_nonneg _) (Finset.prod_nonneg fun _ _ => μExact_nonneg _ _ _)) fun i _ => ?_
  simpa only [conv6Raw, Pi.sub_apply] using
    conv_even_le_zero 3 (μExact (qDiff (z i - x i)) (rDiff (z i - x i))) (flatMarks L i)

def Fine4G {α : Type} [Fintype α] (F : RingTape → α → Space) : Prop :=
  ∀ L : RingTape → α → α → Marks, (𝔼 R, 𝔼 a, 𝔼 b, areaK 4 (F R a) (F R b) (L R a b)) ≤ 1 / 2 ^ 3311

def Fine6G {α : Type} [Fintype α] (F : RingTape → α → Space) : Prop :=
  ∀ L : RingTape → α → α → Marks, (𝔼 R, 𝔼 a, 𝔼 b, areaK 6 (F R a) (F R b) (L R a b)) ≤ 1 / 2 ^ 3504

theorem Fine4G_sample (s : Setup stock) (t : Twiddles) (r : RowWords) (i : Fin 2048) :
    Fine4G (sample s t r i) := by
  intro L
  rw [Exposure.reorder, Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun v _ => ?_
  have hle : (𝔼 u, 𝔼 R, areaK 4 (sample s t r i R u) (sample s t r i R v) (L R u v)) ≤
      hitsReal s t r i (refTrial s t r v i) G4Poly stock.n := by
    refine Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun R _ => ?_
    unfold G4Poly
    rw [polyToSpace_diffMask s t r i R u v]
    exact area4_le_G4Space_any _ _ _
  refine hle.trans ((final_real s t r i (refTrial s t r v i) testReal_G4
    (fun _ => common_ref _ _ _ _ _ _ _)).trans ?_)
  have hcert : (((1 : ℚ) / 2 ^ 6930 + (2048 / 2047 : ℚ) * (sym4WordBound ^ 394 + (1 : ℚ) / 2 ^ 8169) : ℚ) : ℝ) ≤
      (((1 : ℚ) / 2 ^ 3311 : ℚ) : ℝ) := (Rat.cast_le (K := ℝ)).mpr cert_sym4_cost
  push_cast at hcert
  simpa only [AngleCount.cost] using hcert

theorem Fine6G_sample (s : Setup stock) (t : Twiddles) (r : RowWords) (i : Fin 2048) :
    Fine6G (sample s t r i) := by
  intro L
  rw [Exposure.reorder, Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun v _ => ?_
  have hle : (𝔼 u, 𝔼 R, areaK 6 (sample s t r i R u) (sample s t r i R v) (L R u v)) ≤
      hitsReal s t r i (refTrial s t r v i) G6Poly stock.n := by
    refine Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun R _ => ?_
    unfold G6Poly
    rw [polyToSpace_diffMask s t r i R u v]
    exact area6_le_G6Space_any _ _ _
  refine hle.trans ((final_real s t r i (refTrial s t r v i) testReal_G6
    (fun _ => common_ref _ _ _ _ _ _ _)).trans ?_)
  have hcert : (((1 : ℚ) / 2 ^ 6930 + (2048 / 2047 : ℚ) * (sym6WordBound ^ 394 + (1 : ℚ) / 2 ^ 8169) : ℚ) : ℝ) ≤
      (((1 : ℚ) / 2 ^ 3504 : ℚ) : ℝ) := (Rat.cast_le (K := ℝ)).mpr cert_sym6_cost
  push_cast at hcert
  simpa only [AngleCount.cost] using hcert

theorem Fine4G_id : Fine4G (fun _ => (id : Space → Space)) := by
  intro L
  refine Finset.expect_le Finset.univ_nonempty fun R _ =>
    Finset.expect_le Finset.univ_nonempty fun x _ => ?_
  have hle : (𝔼 z : Space, areaK 4 x z (L R x z)) ≤ 𝔼 z : Space, ∏ i : Suffix, H4Word (z i - x i) := by
    refine Finset.expect_le_expect fun z _ => (area4_le_G4Space_any x z (L R x z)).trans ((min_le_right _ _).trans ?_)
    exact Finset.prod_le_prod₀ (fun _ _ => conv4Raw_nonneg _) fun i _ =>
      conv4Raw_le_H4Word (z i - x i) (z i - x i) 0 (by decide) (by simp)
  refine hle.trans ?_
  rw [Fintype.expect_equiv (Equiv.addRight (-x))
    (fun z : Space => ∏ i : Suffix, H4Word (z i - x i))
    (fun Δ : Space => ∏ i : Suffix, H4Word (Δ i))
    (fun z => by simp [sub_eq_add_neg]),
    expect_prod_pi (fun (_ : Suffix) (w : Word) => H4Word w),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, show switched stock = 394 by rfl,
    expect_H4Word_eq_sym4WordBound]
  simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    (Rat.cast_le (K := ℝ)).mpr cert_sym4

theorem Fine6G_id : Fine6G (fun _ => (id : Space → Space)) := by
  intro L
  refine Finset.expect_le Finset.univ_nonempty fun R _ =>
    Finset.expect_le Finset.univ_nonempty fun x _ => ?_
  have hle : (𝔼 z : Space, areaK 6 x z (L R x z)) ≤ 𝔼 z : Space, ∏ i : Suffix, H6Word (z i - x i) := by
    refine Finset.expect_le_expect fun z _ => (area6_le_G6Space_any x z (L R x z)).trans ((min_le_right _ _).trans ?_)
    exact Finset.prod_le_prod₀ (fun _ _ => conv6Raw_nonneg _) fun i _ =>
      conv6Raw_le_H6Word (z i - x i) (z i - x i) 0 (by decide) (by simp)
  refine hle.trans ?_
  rw [Fintype.expect_equiv (Equiv.addRight (-x))
    (fun z : Space => ∏ i : Suffix, H6Word (z i - x i))
    (fun Δ : Space => ∏ i : Suffix, H6Word (Δ i))
    (fun z => by simp [sub_eq_add_neg]),
    expect_prod_pi (fun (_ : Suffix) (w : Word) => H6Word w),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, show switched stock = 394 by rfl,
    expect_H6Word_eq_sym6WordBound]
  simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    (Rat.cast_le (K := ℝ)).mpr cert_sym6

/-! ## Section 2: `lfFactor_le_l2` (`B = √(1/2)`) and `blur_cs_double_gen` -/

theorem lfFactor_le_l2 {β : Type*} [Fintype β] [DecidableEq β]
    (h : (β → ZMod 2) → ℝ) (_hh : ∀ x, 0 ≤ h x) :
    lfFactor (Real.sqrt (1 / 2)) h ≤ Real.sqrt (∑ x : β → ZMod 2, h x ^ 2) := by
  open scoped Classical in
  unfold lfFactor
  refine Finset.sup'_le _ _ fun k _ => ?_
  have hB : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
  rw [div_le_iff₀ (pow_pos hB k)]
  refine topAvg_le h k (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hB.le k)) fun S hS => ?_
  have hcard : (S.card : ℝ) = (2 ^ k : ℝ) := by exact_mod_cast hS
  have hcs : (∑ x ∈ S, h x) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, h x ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) h
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using this
  have hsum_le : ∑ x ∈ S, h x ^ 2 ≤ ∑ x : β → ZMod 2, h x ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  have hsqB : (Real.sqrt (1 / 2 : ℝ) ^ k) ^ 2 = (1 / 2 : ℝ) ^ k := by
    rw [← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (by norm_num)]
  rw [div_pow, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), hsqB,
      one_div, inv_pow, div_le_iff₀ (by positivity)]
  calc (∑ x ∈ S, h x) ^ 2 ≤ (2 ^ k : ℝ) * ∑ x ∈ S, h x ^ 2 := by rwa [← hcard]
    _ ≤ (2 ^ k : ℝ) * ∑ x : β → ZMod 2, h x ^ 2 := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (∑ x : β → ZMod 2, h x ^ 2) * ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k) ^ 2 := by field_simp

theorem blur_cs_double_gen {ρ : Type} [Fintype ρ] [Nonempty ρ]
    (v : Exposure.Trace ρ) (a b : ℕ) (hba : b < a)
    (ha : Seam.ready v a) (hb : Seam.ready v b)
    (P Q : RingTape → ρ → Space → Prop)
    (hmeas : ∀ R z z' x, (∀ j < a, v.get R z j = v.get R z' j) → P R z x → P R z' x)
    (hwid : ∀ R z x, P R z x → ∀ d : Offset, Q R z (x + widen d))
    (Ψ Ψwid : RingTape → ρ → Space → ℝ)
    (hΨ0 : ∀ R z x, 0 ≤ Ψ R z x) (hΨw0 : ∀ R z x, 0 ≤ Ψwid R z x)
    (hΨ_meas : ∀ R z z' x, (∀ j < b, v.get R z j = v.get R z' j) → Ψ R z x = Ψ R z' x)
    (hΨwid : ∀ R z x (d : Offset), Ψ R z x ≤ Ψwid R z (x + widen d))
    {C EΨ : ℝ} (hC0 : 0 ≤ C) (hE0 : 0 ≤ EΨ)
    (hQ : ∀ R z, (𝔼 x, flag (Q R z x)) ≤ C * Ψ R z (v.get R z b))
    (hE : ∀ R z, (𝔼 y : Space, Ψwid R z y) ≤ EΨ) :
    (𝔼 R, 𝔼 z, flag (v.ok R z a ∧ P R z (v.get R z a))) ≤ 2 ^ 20 * Real.sqrt (C * EΨ) := by
  obtain ⟨α, _, _, F, hf, _, hqf⟩ := ha
  obtain ⟨β, _, _, G, hg, _, hqg⟩ := hb
  have h1 : (𝔼 R, 𝔼 z, flag (v.ok R z a ∧ P R z (v.get R z a))) ≤
      (1 / 8) * ∑ i : Cell, 𝔼 R, 𝔼 z, 𝔼 u, flag (v.ok R z a ∧ P R z (F i R u)) := by
    rw [← Finset.expect_sum_comm, Finset.mul_expect]
    exact Finset.expect_le_expect fun R _ => hf R (P R) (hmeas R)
  refine h1.trans ?_
  have hcell_a (i : Cell) :
      (𝔼 R, 𝔼 z, 𝔼 u, flag (v.ok R z a ∧ P R z (F i R u))) ≤
        2 ^ 12 * Real.sqrt (C * EΨ) := by
    have hstep1 (R : RingTape) (z : ρ) :
        (𝔼 u, flag (v.ok R z a ∧ P R z (F i R u))) ≤
          Real.sqrt C * Real.sqrt (norm2 (F i R)) *
            (flag (v.ok R z b) * Real.sqrt (Ψ R z (v.get R z b))) := by
      by_cases hok : v.ok R z a
      · have hokb : v.ok R z b := v.earlier R z a b hba hok
        rw [flag_true hokb, one_mul]
        have hta := Smooth.transfer_at (F i)
          (fun R u => v.ok R z a ∧ P R z (F i R u))
          (fun R x => Q R z x) R
          (fun u hu d => hwid R z (F i R u) hu.2 d)
        have hcs : (𝔼 x, density (F i R) x * flag (Q R z x)) ≤
            Real.sqrt (norm2 (F i R)) * Real.sqrt (C * Ψ R z (v.get R z b)) := by
          apply le_of_sq_le_sq _ (by positivity)
          rw [mul_pow, Real.sq_sqrt (Smooth.norm_nonneg _),
              Real.sq_sqrt (mul_nonneg hC0 (hΨ0 _ _ _))]
          refine (Smooth.cauchy _ _).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (Smooth.norm_nonneg _)
          refine le_trans ?_ (hQ R z)
          refine Finset.expect_le_expect fun x _ => ?_
          unfold flag; split <;> norm_num
        refine (hta.trans hcs).trans_eq ?_
        rw [Real.sqrt_mul hC0]; ring
      · have h0 : ∀ u, flag (v.ok R z a ∧ P R z (F i R u)) = 0 :=
          fun u => flag_false (fun h => hok h.1)
        simp only [h0, Fintype.expect_const]
        exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (mul_nonneg (flag_nonneg _) (Real.sqrt_nonneg _))
    have hstep2 (R : RingTape) :
        (𝔼 z, flag (v.ok R z b) * Real.sqrt (Ψ R z (v.get R z b))) ≤
          (1 / 8) * ∑ j : Cell, Real.sqrt (norm2 (G j R)) * Real.sqrt EΨ := by
      have hoff := offers_nonneg v b G hg R
        (fun z y => Real.sqrt (Ψ R z y))
        (fun _ _ => Real.sqrt_nonneg _)
        (fun z z' y hh => by rw [hΨ_meas R z z' y hh])
      refine hoff.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by norm_num))
      refine Finset.expect_le Finset.univ_nonempty fun z _ => ?_
      have hblur : (𝔼 u, flag (v.ok R z b) * Real.sqrt (Ψ R z (G j R u))) ≤
          𝔼 y, density (G j R) y * Real.sqrt (Ψwid R z y) := by
        rw [density, Smooth.change, ← Finset.univ_product_univ, Finset.expect_product]
        refine Finset.expect_le_expect fun u _ => ?_
        refine Finset.le_expect Finset.univ_nonempty fun d _ => ?_
        have hfl : flag (v.ok R z b) ≤ 1 := by unfold flag; split <;> norm_num
        have h1' : flag (v.ok R z b) * Real.sqrt (Ψ R z (G j R u)) ≤
            Real.sqrt (Ψ R z (G j R u)) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hfl (Real.sqrt_nonneg _)
        exact h1'.trans (Real.sqrt_le_sqrt (hΨwid R z (G j R u) d))
      refine hblur.trans ?_
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt (Smooth.norm_nonneg _), Real.sq_sqrt hE0]
      refine (Smooth.cauchy _ _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (Smooth.norm_nonneg _)
      have hsq : (𝔼 y, (Real.sqrt (Ψwid R z y)) ^ 2) = 𝔼 y, Ψwid R z y :=
        Finset.expect_congr rfl fun y _ => Real.sq_sqrt (hΨw0 _ _ _)
      rw [hsq]
      exact hE R z
    have hstep3 :
        (𝔼 R, 𝔼 z, 𝔼 u, flag (v.ok R z a ∧ P R z (F i R u))) ≤
          Real.sqrt C * Real.sqrt EΨ *
            ((1 / 8) * ∑ j : Cell, 𝔼 R, Real.sqrt (norm2 (F i R)) * Real.sqrt (norm2 (G j R))) := by
      have hA : (𝔼 R, 𝔼 z, 𝔼 u, flag (v.ok R z a ∧ P R z (F i R u))) ≤
          𝔼 R, Real.sqrt C * Real.sqrt (norm2 (F i R)) *
            ((1 / 8) * ∑ j : Cell, Real.sqrt (norm2 (G j R)) * Real.sqrt EΨ) := by
        refine Finset.expect_le_expect fun R _ => ?_
        refine (Finset.expect_le_expect fun z _ => hstep1 R z).trans ?_
        rw [← Finset.mul_expect]
        exact mul_le_mul_of_nonneg_left (hstep2 R) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      refine hA.trans_eq ?_
      have hRHS_eq :
          Real.sqrt C * Real.sqrt EΨ *
            ((1 / 8) * ∑ j : Cell, 𝔼 R, Real.sqrt (norm2 (F i R)) * Real.sqrt (norm2 (G j R))) =
          𝔼 R, ∑ j : Cell,
            Real.sqrt C * Real.sqrt EΨ * ((1 / 8) * (Real.sqrt (norm2 (F i R)) * Real.sqrt (norm2 (G j R)))) := by
        rw [Finset.expect_sum_comm, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_expect, Finset.mul_expect]
      rw [hRHS_eq]
      refine Finset.expect_congr rfl fun R _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    refine hstep3.trans ?_
    have hcsR (j : Cell) :
        (𝔼 R, Real.sqrt (norm2 (F i R)) * Real.sqrt (norm2 (G j R))) ≤ 2 ^ 4 := by
      apply le_of_sq_le_sq _ (by positivity)
      refine (Smooth.cauchy _ _).trans ?_
      have hF : (𝔼 R, (Real.sqrt (norm2 (F i R))) ^ 2) = 𝔼 R, norm2 (F i R) :=
        Finset.expect_congr rfl fun R _ => Real.sq_sqrt (Smooth.norm_nonneg _)
      have hG : (𝔼 R, (Real.sqrt (norm2 (G j R))) ^ 2) = 𝔼 R, norm2 (G j R) :=
        Finset.expect_congr rfl fun R _ => Real.sq_sqrt (Smooth.norm_nonneg _)
      rw [hF, hG]
      refine (mul_le_mul (hqf i).light (hqg j).light
        (Finset.expect_nonneg fun _ _ => Smooth.norm_nonneg _) (by positivity)).trans ?_
      norm_num
    have hsum_j : (1 / 8) * ∑ j : Cell, 𝔼 R, Real.sqrt (norm2 (F i R)) * Real.sqrt (norm2 (G j R)) ≤
        2 ^ 12 := by
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hcsR j) (by norm_num)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; norm_num
    rw [Real.sqrt_mul hC0]
    refine (mul_le_mul_of_nonneg_left hsum_j (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans_eq ?_
    ring
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hcell_a i) (by norm_num)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

/-! ## Section 3: Time-domain multi-digit induction for `Sym^4` (`sym84`) and `Sym^2` (`sym162`) -/

private def getSym84 (t : O8 (O8 (O8 (O8 ℕ)))) (a b c d : ℕ) : ℕ :=
  o8Get (o8Get (o8Get (o8Get t a) b) c) d

private def getSym162 (t : O16 (O16 ℕ)) (a b : ℕ) : ℕ :=
  o16Get (o16Get t a) b

private theorem listEqNat_true : ∀ (l1 l2 : List ℕ), listEqNat l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | _ :: _, [], h => by simp [listEqNat] at h
  | [], _ :: _, h => by simp [listEqNat] at h
  | x :: xs, y :: ys, h => by
    simp only [listEqNat, Bool.and_eq_true, Nat.beq_eq] at h
    rw [h.1, listEqNat_true xs ys h.2]

private theorem listEqT4_true : ∀ (l1 l2 : List (ℕ × ℕ × ℕ × ℕ)), listEqT4 l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | _ :: _, [], h => by simp [listEqT4] at h
  | [], _ :: _, h => by simp [listEqT4] at h
  | (a1, b1, c1, d1) :: xs, (a2, b2, c2, d2) :: ys, h => by
    simp only [listEqT4, Bool.and_eq_true, Nat.beq_eq] at h
    rw [h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, listEqT4_true xs ys h.2]

private theorem listEqT2_true : ∀ (l1 l2 : List (ℕ × ℕ)), listEqT2 l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | _ :: _, [], h => by simp [listEqT2] at h
  | [], _ :: _, h => by simp [listEqT2] at h
  | (a1, b1) :: xs, (a2, b2) :: ys, h => by
    simp only [listEqT2, Bool.and_eq_true, Nat.beq_eq] at h
    rw [h.1.1, h.1.2, listEqT2_true xs ys h.2]

private theorem foldl_add_list {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private theorem foldl_cond_sum (p : ℕ → Bool) (g : ℕ → ℕ) (f : ℕ → ℕ) :
    (((List.range 4).foldl (fun acc u => cond (p u) (g u :: acc) acc) []).map f).sum =
      ∑ u : Fin 4, if p u.val = true then f (g u.val) else 0 := by
  have hr4 : List.range 4 = [0, 1, 2, 3] := rfl
  rw [hr4, Fin.sum_univ_four]
  cases h0 : p 0 <;> cases h1 : p 1 <;> cases h2 : p 2 <;> cases h3 : p 3 <;>
    simp [h0, h1, h2, h3] <;> omega

private theorem tr5_list_spec (dc db : Fin 4) (s : Fin 8) (t : Fin 4) :
    o4Get (o8Get (o4Get (o4Get litTrans5 dc.val) db.val) s.val) t.val =
      (List.range 4).foldl (fun acc u =>
        cond (Nat.beq (tagDigit5 db.val dc.val u s.val) t.val)
             (nextState5 db.val dc.val u s.val :: acc) acc) [] := by
  have h := ok_tr5
  simp only [checkTrans5, List.all_eq_true, List.mem_range] at h
  exact listEqNat_true _ _ (h dc.val dc.isLt db.val db.isLt s.val s.isLt t.val t.isLt)

private theorem trR3L_list_spec (dc dd db : Fin 4) (s : Fin 16) (t : Fin 4) :
    o4Get (o16Get (o4Get (o4Get (o4Get litTransR3L dc.val) dd.val) db.val) s.val) t.val =
      (List.range 4).foldl (fun acc u =>
        cond (Nat.beq (tagDigitR3L db.val dc.val dd.val u s.val) t.val)
             (nextStateR3L db.val dc.val dd.val u s.val :: acc) acc) [] := by
  have h := ok_trR3L
  simp only [checkTransR3L, List.all_eq_true, List.mem_range] at h
  exact listEqNat_true _ _ (h dc.val dc.isLt dd.val dd.isLt db.val db.isLt s.val s.isLt t.val t.isLt)

private theorem tagDigit5_lt (db dc u s : ℕ) : tagDigit5 db dc u s < 4 := by
  have hdt : ∀ n, digTagB n < 4 := fun n => by unfold digTagB; split <;> decide
  have h1 := hdt ((u + db + s % 2) % 4)
  have h2 := hdt ((u + dc + (s / 2) % 2) % 4)
  have h3 := hdt ((2 * u + (s / 4) % 2) % 4)
  unfold tagDigit5
  generalize digTagB ((u + db + s % 2) % 4) = x1 at h1 ⊢
  generalize digTagB ((u + dc + (s / 2) % 2) % 4) = x2 at h2 ⊢
  generalize digTagB ((2 * u + (s / 4) % 2) % 4) = x3 at h3 ⊢
  interval_cases x1 <;> interval_cases x2 <;> interval_cases x3 <;> decide

private theorem nextState5_lt (db dc u : Fin 4) (s : Fin 8) : nextState5 db.val dc.val u.val s.val < 8 := by
  revert db dc u s; decide +kernel

private theorem tagDigitR3L_lt (db dc dd u s : ℕ) : tagDigitR3L db dc dd u s < 4 := by
  have hdt : ∀ n, digTagB n < 4 := fun n => by unfold digTagB; split <;> decide
  have h1 := hdt ((u + db + s % 2) % 4)
  have h2 := hdt ((u + dc + (s / 2) % 2) % 4)
  have h3 := hdt ((u + dd + (s / 4) % 2) % 4)
  have h4 := hdt ((2 * u + (s / 8) % 2) % 4)
  unfold tagDigitR3L
  generalize digTagB ((u + db + s % 2) % 4) = x1 at h1 ⊢
  generalize digTagB ((u + dc + (s / 2) % 2) % 4) = x2 at h2 ⊢
  generalize digTagB ((u + dd + (s / 4) % 2) % 4) = x3 at h3 ⊢
  generalize digTagB ((2 * u + (s / 8) % 2) % 4) = x4 at h4 ⊢
  interval_cases x1 <;> interval_cases x2 <;> interval_cases x3 <;> interval_cases x4 <;> decide

private theorem nextStateR3L_lt (db dc dd u : Fin 4) (s : Fin 16) :
    nextStateR3L db.val dc.val dd.val u.val s.val < 16 := by
  revert db dc dd u s; decide +kernel

private theorem unroll4_eq (f : ℕ → ℕ → ℕ) (g : ℕ → ℕ) (init : ℕ)
    (h : ∀ tot i, i < 4 → f tot i = tot + g i) :
    f (f (f (f init 0) 1) 2) 3 = init + ∑ i : Fin 4, g i.val := by
  rw [h _ 0 (by decide), h _ 1 (by decide), h _ 2 (by decide), h _ 3 (by decide), Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 4).val = 2 from rfl, show (3 : Fin 4).val = 3 from rfl]
  omega

private theorem evalRowO84_gen (trDc : O4 (O8 (O4 (List ℕ)))) (tv : O8 (O8 (O8 (O8 ℕ)))) (a b c d : Fin 8) :
    evalRowO84 trDc tv a.val b.val c.val d.val =
      ∑ db : Fin 4, ∑ ta : Fin 4, ∑ tb : Fin 4, ∑ tc : Fin 4,
        let la := o4Get (o8Get (o4Get trDc db.val) a.val) ta.val
        let lb := o4Get (o8Get (o4Get trDc db.val) b.val) tb.val
        let lc := o4Get (o8Get (o4Get trDc db.val) c.val) tc.val
        let ld := o4Get (o8Get (o4Get trDc db.val) d.val) (xor3 (xor3 ta.val tb.val) tc.val)
        (la.map fun n0 => (lb.map fun n1 => (lc.map fun n2 => (ld.map fun n3 =>
          getSym84 tv n0 n1 n2 n3).sum).sum).sum).sum := by
  have hstep4 : ∀ (la lb lc ld : List ℕ) (tot : ℕ),
      la.foldl (fun tot n0 =>
        let t0 := o8Get tv n0
        lb.foldl (fun tot n1 =>
          let t1 := o8Get t0 n1
          lc.foldl (fun tot n2 =>
            let t2 := o8Get t1 n2
            ld.foldl (fun tot n3 => tot + o8Get t2 n3) tot) tot) tot) tot =
      tot + (la.map fun n0 => (lb.map fun n1 => (lc.map fun n2 => (ld.map fun n3 =>
        getSym84 tv n0 n1 n2 n3).sum).sum).sum).sum := by
    intro la lb lc ld tot
    have h1 : ∀ t2 init, ld.foldl (fun acc n3 => acc + o8Get t2 n3) init =
        init + (ld.map fun n3 => o8Get t2 n3).sum := fun t2 init => foldl_add_list ld _ init
    simp_rw [h1]
    have h2 : ∀ t1 init, lc.foldl (fun acc n2 => acc + (ld.map fun n3 => o8Get (o8Get t1 n2) n3).sum) init =
        init + (lc.map fun n2 => (ld.map fun n3 => o8Get (o8Get t1 n2) n3).sum).sum :=
      fun t1 init => foldl_add_list lc _ init
    simp_rw [h2]
    have h3 : ∀ t0 init, lb.foldl (fun acc n1 => acc + (lc.map fun n2 => (ld.map fun n3 =>
          o8Get (o8Get (o8Get t0 n1) n2) n3).sum).sum) init =
        init + (lb.map fun n1 => (lc.map fun n2 => (ld.map fun n3 =>
          o8Get (o8Get (o8Get t0 n1) n2) n3).sum).sum).sum :=
      fun t0 init => foldl_add_list lb _ init
    simp_rw [h3]
    exact foldl_add_list la _ tot
  delta evalRowO84
  extract_lets stepDb
  refine (unroll4_eq stepDb (fun db => ∑ ta : Fin 4, ∑ tb : Fin 4, ∑ tc : Fin 4,
      let la := o4Get (o8Get (o4Get trDc db) a.val) ta.val
      let lb := o4Get (o8Get (o4Get trDc db) b.val) tb.val
      let lc := o4Get (o8Get (o4Get trDc db) c.val) tc.val
      let ld := o4Get (o8Get (o4Get trDc db) d.val) (xor3 (xor3 ta.val tb.val) tc.val)
      (la.map fun n0 => (lb.map fun n1 => (lc.map fun n2 => (ld.map fun n3 =>
        getSym84 tv n0 n1 n2 n3).sum).sum).sum).sum) 0 ?_).trans (zero_add _)
  intro tot db _
  dsimp (config := { zeta := false }) only [stepDb]
  extract_lets trDb sa sb sc sd stepTa
  refine unroll4_eq stepTa (fun ta => ∑ tb : Fin 4, ∑ tc : Fin 4,
      let la := o4Get sa ta
      let lb := o4Get sb tb.val
      let lc := o4Get sc tc.val
      let ld := o4Get sd (xor3 (xor3 ta tb.val) tc.val)
      (la.map fun n0 => (lb.map fun n1 => (lc.map fun n2 => (ld.map fun n3 =>
        getSym84 tv n0 n1 n2 n3).sum).sum).sum).sum) tot ?_
  intro tot1 ta _
  dsimp (config := { zeta := false }) only [stepTa]
  cases o4Get sa ta with
  | nil => simp
  | cons x0 xs0 =>
    dsimp (config := { zeta := false }) only
    extract_lets stepTb
    refine unroll4_eq stepTb (fun tb => ∑ tc : Fin 4,
        let lb := o4Get sb tb
        let lc := o4Get sc tc.val
        let ld := o4Get sd (xor3 (xor3 ta tb) tc.val)
        ((x0 :: xs0).map fun n0 => (lb.map fun n1 => (lc.map fun n2 => (ld.map fun n3 =>
          getSym84 tv n0 n1 n2 n3).sum).sum).sum).sum) tot1 ?_
    intro tot2 tb _
    dsimp (config := { zeta := false }) only [stepTb]
    cases o4Get sb tb with
    | nil => simp
    | cons x1 xs1 =>
      dsimp (config := { zeta := false }) only
      extract_lets tab stepTc
      refine unroll4_eq stepTc (fun tc =>
          let lc := o4Get sc tc
          let ld := o4Get sd (xor3 tab tc)
          ((x0 :: xs0).map fun n0 => ((x1 :: xs1).map fun n1 => (lc.map fun n2 => (ld.map fun n3 =>
            getSym84 tv n0 n1 n2 n3).sum).sum).sum).sum) tot2 ?_
      intro tot3 tc _
      dsimp (config := { zeta := false }) only [stepTc]
      cases o4Get sc tc <;> cases o4Get sd (xor3 tab tc) <;>
        [simp; simp; simp; exact hstep4 _ _ _ _ tot3]

private theorem evalRowO84_eq (dc : Fin 4) (tv : O8 (O8 (O8 (O8 ℕ)))) (a b c d : Fin 8) :
    evalRowO84 (o4Get litTrans5 dc.val) tv a.val b.val c.val d.val =
      ∑ db : Fin 4, ∑ u0 : Fin 4, ∑ u1 : Fin 4, ∑ u2 : Fin 4, ∑ u3 : Fin 4,
        if xor3 (xor3 (tagDigit5 db.val dc.val u0.val a.val)
                      (tagDigit5 db.val dc.val u1.val b.val))
                (tagDigit5 db.val dc.val u2.val c.val) =
           tagDigit5 db.val dc.val u3.val d.val then
          getSym84 tv (nextState5 db.val dc.val u0.val a.val)
                      (nextState5 db.val dc.val u1.val b.val)
                      (nextState5 db.val dc.val u2.val c.val)
                      (nextState5 db.val dc.val u3.val d.val)
        else 0 := by
  have hgen := evalRowO84_gen (o4Get litTrans5 dc.val) tv a b c d
  generalize hTeq : o4Get litTrans5 dc.val = T at hgen ⊢
  have hTspec : ∀ (db : Fin 4) (s : Fin 8) (t : Fin 4),
      o4Get (o8Get (o4Get T db.val) s.val) t.val =
      (List.range 4).foldl (fun acc u =>
        cond (Nat.beq (tagDigit5 db.val dc.val u s.val) t.val)
             (nextState5 db.val dc.val u s.val :: acc) acc) [] := by
    intro db s t; rw [← hTeq]; exact tr5_list_spec dc db s t
  clear hTeq
  rw [hgen]
  refine Finset.sum_congr rfl fun db _ => ?_
  have hx_lt : ∀ ta tb tc : Fin 4, xor3 (xor3 ta.val tb.val) tc.val < 4 := by
    intro ta tb tc; revert ta tb tc; decide +kernel
  have hexp : ∀ ta tb tc : Fin 4,
      (let la := o4Get (o8Get (o4Get T db.val) a.val) ta.val
       let lb := o4Get (o8Get (o4Get T db.val) b.val) tb.val
       let lc := o4Get (o8Get (o4Get T db.val) c.val) tc.val
       let ld := o4Get (o8Get (o4Get T db.val) d.val) (xor3 (xor3 ta.val tb.val) tc.val)
       (la.map fun n0 => (lb.map fun n1 => (lc.map fun n2 => (ld.map fun n3 =>
         getSym84 tv n0 n1 n2 n3).sum).sum).sum).sum) =
      ∑ u0 : Fin 4, ∑ u1 : Fin 4, ∑ u2 : Fin 4, ∑ u3 : Fin 4,
        if tagDigit5 db.val dc.val u0.val a.val = ta.val ∧
           tagDigit5 db.val dc.val u1.val b.val = tb.val ∧
           tagDigit5 db.val dc.val u2.val c.val = tc.val ∧
           tagDigit5 db.val dc.val u3.val d.val = xor3 (xor3 ta.val tb.val) tc.val then
          getSym84 tv (nextState5 db.val dc.val u0.val a.val)
                      (nextState5 db.val dc.val u1.val b.val)
                      (nextState5 db.val dc.val u2.val c.val)
                      (nextState5 db.val dc.val u3.val d.val)
        else 0 := by
    intro ta tb tc
    let td : Fin 4 := ⟨xor3 (xor3 ta.val tb.val) tc.val, hx_lt ta tb tc⟩
    change (((o4Get (o8Get (o4Get T db.val) a.val) ta.val).map fun n0 =>
      ((o4Get (o8Get (o4Get T db.val) b.val) tb.val).map fun n1 =>
        ((o4Get (o8Get (o4Get T db.val) c.val) tc.val).map fun n2 =>
          ((o4Get (o8Get (o4Get T db.val) d.val) td.val).map fun n3 =>
            getSym84 tv n0 n1 n2 n3).sum).sum).sum).sum) = _
    rw [hTspec db a ta, hTspec db b tb, hTspec db c tc, hTspec db d td, foldl_cond_sum]
    refine Finset.sum_congr rfl fun u0 _ => ?_
    simp_rw [foldl_cond_sum]
    by_cases h0 : tagDigit5 db.val dc.val u0.val a.val = ta.val
    · simp only [Nat.beq_eq, h0, ↓reduceIte, true_and]
      refine Finset.sum_congr rfl fun u1 _ => ?_
      by_cases h1 : tagDigit5 db.val dc.val u1.val b.val = tb.val
      · simp only [h1, ↓reduceIte, true_and]
        refine Finset.sum_congr rfl fun u2 _ => ?_
        by_cases h2 : tagDigit5 db.val dc.val u2.val c.val = tc.val
        · simp only [h2, ↓reduceIte, true_and]
          refine Finset.sum_congr rfl fun u3 _ => ?_
          simp only [td]
        · simp [h2]
      · simp [h1]
    · simp [Nat.beq_eq, h0]
  simp_rw [hexp]
  have hL :
      (∑ ta : Fin 4, ∑ tb : Fin 4, ∑ tc : Fin 4, ∑ u0 : Fin 4, ∑ u1 : Fin 4, ∑ u2 : Fin 4, ∑ u3 : Fin 4,
        if tagDigit5 db.val dc.val u0.val a.val = ta.val ∧
           tagDigit5 db.val dc.val u1.val b.val = tb.val ∧
           tagDigit5 db.val dc.val u2.val c.val = tc.val ∧
           tagDigit5 db.val dc.val u3.val d.val = xor3 (xor3 ta.val tb.val) tc.val then
          getSym84 tv (nextState5 db.val dc.val u0.val a.val)
                      (nextState5 db.val dc.val u1.val b.val)
                      (nextState5 db.val dc.val u2.val c.val)
                      (nextState5 db.val dc.val u3.val d.val)
        else 0) =
      ∑ u : Fin 4 × Fin 4 × Fin 4 × Fin 4, ∑ p : Fin 4 × Fin 4 × Fin 4,
        if tagDigit5 db.val dc.val u.1.val a.val = p.1.val ∧
           tagDigit5 db.val dc.val u.2.1.val b.val = p.2.1.val ∧
           tagDigit5 db.val dc.val u.2.2.1.val c.val = p.2.2.val ∧
           tagDigit5 db.val dc.val u.2.2.2.val d.val = xor3 (xor3 p.1.val p.2.1.val) p.2.2.val then
          getSym84 tv (nextState5 db.val dc.val u.1.val a.val)
                      (nextState5 db.val dc.val u.2.1.val b.val)
                      (nextState5 db.val dc.val u.2.2.1.val c.val)
                      (nextState5 db.val dc.val u.2.2.2.val d.val)
        else 0 := by
    conv_rhs => rw [Finset.sum_comm]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ta _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun tb _ => Finset.sum_congr rfl fun tc _ => ?_
    symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u0 _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u1 _ => ?_
    rw [Fintype.sum_prod_type]
  have hR :
      (∑ u0 : Fin 4, ∑ u1 : Fin 4, ∑ u2 : Fin 4, ∑ u3 : Fin 4,
        if xor3 (xor3 (tagDigit5 db.val dc.val u0.val a.val)
                      (tagDigit5 db.val dc.val u1.val b.val))
                (tagDigit5 db.val dc.val u2.val c.val) =
           tagDigit5 db.val dc.val u3.val d.val then
          getSym84 tv (nextState5 db.val dc.val u0.val a.val)
                      (nextState5 db.val dc.val u1.val b.val)
                      (nextState5 db.val dc.val u2.val c.val)
                      (nextState5 db.val dc.val u3.val d.val)
        else 0) =
      ∑ u : Fin 4 × Fin 4 × Fin 4 × Fin 4,
        if xor3 (xor3 (tagDigit5 db.val dc.val u.1.val a.val)
                      (tagDigit5 db.val dc.val u.2.1.val b.val))
                (tagDigit5 db.val dc.val u.2.2.1.val c.val) =
           tagDigit5 db.val dc.val u.2.2.2.val d.val then
          getSym84 tv (nextState5 db.val dc.val u.1.val a.val)
                      (nextState5 db.val dc.val u.2.1.val b.val)
                      (nextState5 db.val dc.val u.2.2.1.val c.val)
                      (nextState5 db.val dc.val u.2.2.2.val d.val)
        else 0 := by
    symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u0 _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u1 _ => ?_
    rw [Fintype.sum_prod_type]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun u _ => ?_
  let p0 : Fin 4 × Fin 4 × Fin 4 :=
    (⟨tagDigit5 db.val dc.val u.1.val a.val, tagDigit5_lt _ _ _ _⟩,
     ⟨tagDigit5 db.val dc.val u.2.1.val b.val, tagDigit5_lt _ _ _ _⟩,
     ⟨tagDigit5 db.val dc.val u.2.2.1.val c.val, tagDigit5_lt _ _ _ _⟩)
  rw [Finset.sum_eq_single p0]
  · simp only [p0, true_and]
    by_cases h : tagDigit5 db.val dc.val u.2.2.2.val d.val =
        xor3 (xor3 (tagDigit5 db.val dc.val u.1.val a.val)
                   (tagDigit5 db.val dc.val u.2.1.val b.val))
             (tagDigit5 db.val dc.val u.2.2.1.val c.val)
    · simp only [h, ↓reduceIte]
    · have h' : ¬(xor3 (xor3 (tagDigit5 db.val dc.val u.1.val a.val)
                             (tagDigit5 db.val dc.val u.2.1.val b.val))
                       (tagDigit5 db.val dc.val u.2.2.1.val c.val) =
                  tagDigit5 db.val dc.val u.2.2.2.val d.val) := fun heq => h heq.symm
      simp only [h, h', ↓reduceIte]
  · intro p _ hp
    have hnot : ¬(tagDigit5 db.val dc.val u.1.val a.val = p.1.val ∧
        tagDigit5 db.val dc.val u.2.1.val b.val = p.2.1.val ∧
        tagDigit5 db.val dc.val u.2.2.1.val c.val = p.2.2.val ∧
        tagDigit5 db.val dc.val u.2.2.2.val d.val = xor3 (xor3 p.1.val p.2.1.val) p.2.2.val) := by
      rintro ⟨h0, h1, h2, _⟩
      exact hp (Prod.ext (Fin.ext h0.symm) (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)))
    simp only [hnot, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ p0) h

private theorem evalRowO162_gen (trDcDd : O4 (O16 (O4 (List ℕ)))) (tv : O16 (O16 ℕ)) (a b : Fin 16) :
    evalRowO162 trDcDd tv a.val b.val =
      ∑ db : Fin 4, ∑ t : Fin 4,
        let la := o4Get (o16Get (o4Get trDcDd db.val) a.val) t.val
        let lb := o4Get (o16Get (o4Get trDcDd db.val) b.val) t.val
        (la.map fun n0 => (lb.map fun n1 => getSym162 tv n0 n1).sum).sum := by
  have hstep2 : ∀ (la lb : List ℕ) (tot : ℕ),
      la.foldl (fun tot n0 => let r0 := o16Get tv n0; lb.foldl (fun tot n1 => tot + o16Get r0 n1) tot) tot =
      tot + (la.map fun n0 => (lb.map fun n1 => getSym162 tv n0 n1).sum).sum := by
    intro la lb tot
    have h1 : ∀ r0 init, lb.foldl (fun acc n1 => acc + o16Get r0 n1) init =
        init + (lb.map fun n1 => o16Get r0 n1).sum := fun r0 init => foldl_add_list lb _ init
    simp_rw [h1]
    exact foldl_add_list la _ tot
  delta evalRowO162
  extract_lets stepDb
  refine (unroll4_eq stepDb (fun db => ∑ t : Fin 4,
      let la := o4Get (o16Get (o4Get trDcDd db) a.val) t.val
      let lb := o4Get (o16Get (o4Get trDcDd db) b.val) t.val
      (la.map fun n0 => (lb.map fun n1 => getSym162 tv n0 n1).sum).sum) 0 ?_).trans (zero_add _)
  intro tot db _
  dsimp (config := { zeta := false }) only [stepDb]
  extract_lets trDb sa sb stepT
  refine unroll4_eq stepT (fun t =>
      let la := o4Get sa t
      let lb := o4Get sb t
      (la.map fun n0 => (lb.map fun n1 => getSym162 tv n0 n1).sum).sum) tot ?_
  intro tot1 t _
  dsimp (config := { zeta := false }) only [stepT]
  cases o4Get sa t <;> cases o4Get sb t <;>
    [simp; simp; simp; exact hstep2 _ _ tot1]

private theorem evalRowO162_eq (dc dd : Fin 4) (tv : O16 (O16 ℕ)) (a b : Fin 16) :
    evalRowO162 (o4Get (o4Get litTransR3L dc.val) dd.val) tv a.val b.val =
      ∑ db : Fin 4, ∑ u0 : Fin 4, ∑ u1 : Fin 4,
        if tagDigitR3L db.val dc.val dd.val u0.val a.val =
           tagDigitR3L db.val dc.val dd.val u1.val b.val then
          getSym162 tv (nextStateR3L db.val dc.val dd.val u0.val a.val)
                       (nextStateR3L db.val dc.val dd.val u1.val b.val)
        else 0 := by
  have hgen := evalRowO162_gen (o4Get (o4Get litTransR3L dc.val) dd.val) tv a b
  generalize hTeq : o4Get (o4Get litTransR3L dc.val) dd.val = T at hgen ⊢
  have hTspec : ∀ (db : Fin 4) (s : Fin 16) (t : Fin 4),
      o4Get (o16Get (o4Get T db.val) s.val) t.val =
      (List.range 4).foldl (fun acc u =>
        cond (Nat.beq (tagDigitR3L db.val dc.val dd.val u s.val) t.val)
             (nextStateR3L db.val dc.val dd.val u s.val :: acc) acc) [] := by
    intro db s t; rw [← hTeq]; exact trR3L_list_spec dc dd db s t
  clear hTeq
  rw [hgen]
  refine Finset.sum_congr rfl fun db _ => ?_
  have hexp : ∀ t : Fin 4,
      (((o4Get (o16Get (o4Get T db.val) a.val) t.val).map fun n0 =>
        ((o4Get (o16Get (o4Get T db.val) b.val) t.val).map fun n1 =>
          getSym162 tv n0 n1).sum).sum) =
      ∑ u0 : Fin 4, ∑ u1 : Fin 4,
        if tagDigitR3L db.val dc.val dd.val u0.val a.val = t.val ∧
           tagDigitR3L db.val dc.val dd.val u1.val b.val = t.val then
          getSym162 tv (nextStateR3L db.val dc.val dd.val u0.val a.val)
                       (nextStateR3L db.val dc.val dd.val u1.val b.val)
        else 0 := by
    intro t
    rw [hTspec db a t, hTspec db b t, foldl_cond_sum]
    refine Finset.sum_congr rfl fun u0 _ => ?_
    simp_rw [foldl_cond_sum]
    by_cases h0 : tagDigitR3L db.val dc.val dd.val u0.val a.val = t.val
    · simp only [Nat.beq_eq, h0, ↓reduceIte, true_and]
    · simp [Nat.beq_eq, h0]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u0 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u1 _ => ?_
  let t0 : Fin 4 := ⟨tagDigitR3L db.val dc.val dd.val u0.val a.val, tagDigitR3L_lt _ _ _ _ _⟩
  rw [Finset.sum_eq_single t0]
  · simp only [t0, true_and]
    by_cases h : tagDigitR3L db.val dc.val dd.val u1.val b.val =
        tagDigitR3L db.val dc.val dd.val u0.val a.val
    · rw [h]
    · have h' : ¬(tagDigitR3L db.val dc.val dd.val u0.val a.val =
          tagDigitR3L db.val dc.val dd.val u1.val b.val) := fun heq => h heq.symm
      simp only [h, h', ↓reduceIte]
  · intro t _ ht
    have hnot : ¬(tagDigitR3L db.val dc.val dd.val u0.val a.val = t.val ∧
        tagDigitR3L db.val dc.val dd.val u1.val b.val = t.val) := by
      rintro ⟨h0, _⟩; exact ht (Fin.ext h0.symm)
    simp only [hnot, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ t0) h

private theorem sym84_0_eq (a b c d : Fin 8) : getSym84 sym84_0 a.val b.val c.val d.val = 1 := by
  have h := ok_sym84_0
  simp only [List.all_eq_true, List.mem_range, Nat.beq_eq] at h
  exact h a.val a.isLt b.val b.isLt c.val c.isLt d.val d.isLt

private theorem sym162_0_eq (a b : Fin 16) : getSym162 sym162_0 a.val b.val = 1 := by
  have h := ok_sym162_0
  simp only [List.all_eq_true, List.mem_range, Nat.beq_eq] at h
  exact h a.val a.isLt b.val b.isLt

private theorem sym84_sp_of (t : O8 (O8 (O8 (O8 ℕ)))) (h : checkO84SymParity t = true) :
    (∀ a b c d : Fin 8,
      (a.val ≤ b.val ∧ b.val ≤ c.val ∧ c.val ≤ d.val →
        pop3 (xor3 (xor3 a.val b.val) (xor3 c.val d.val)) % 2 ≠ 0 →
        getSym84 t a.val b.val c.val d.val = 0) ∧
      (¬(a.val ≤ b.val ∧ b.val ≤ c.val ∧ c.val ≤ d.val) →
        getSym84 t a.val b.val c.val d.val = getSym84 t b.val a.val c.val d.val ∧
        getSym84 t a.val b.val c.val d.val = getSym84 t a.val c.val b.val d.val ∧
        getSym84 t a.val b.val c.val d.val = getSym84 t a.val b.val d.val c.val)) := by
  intro a b c d
  simp only [checkO84SymParity, List.all_eq_true, List.mem_range] at h
  have hab := h a.val a.isLt b.val b.isLt c.val c.isLt d.val d.isLt
  constructor
  · intro hord hodd
    have hcond : (Nat.ble a.val b.val && Nat.ble b.val c.val && Nat.ble c.val d.val) = true := by
      simp [Nat.ble_eq, hord.1, hord.2.1, hord.2.2]
    have hneq : Nat.beq (pop3 (xor3 (xor3 a.val b.val) (xor3 c.val d.val)) % 2) 0 = false := by
      cases hb : Nat.beq (pop3 (xor3 (xor3 a.val b.val) (xor3 c.val d.val)) % 2) 0
      · rfl
      · exact absurd (Nat.beq_eq.mp hb) hodd
    simp only [hcond, hneq, Bool.cond_true, Bool.cond_false, Nat.beq_eq] at hab
    exact hab
  · intro hnot
    have hcond : (Nat.ble a.val b.val && Nat.ble b.val c.val && Nat.ble c.val d.val) = false := by
      cases hb : (Nat.ble a.val b.val && Nat.ble b.val c.val && Nat.ble c.val d.val)
      · rfl
      · simp only [Bool.and_eq_true, Nat.ble_eq] at hb
        exact absurd ⟨hb.1.1, hb.1.2, hb.2⟩ hnot
    simp only [hcond, Bool.cond_false, Bool.and_eq_true, Nat.beq_eq] at hab
    exact ⟨hab.1.1, hab.1.2, hab.2⟩

private theorem sym84_adj_swaps (t : O8 (O8 (O8 (O8 ℕ)))) (h : checkO84SymParity t = true)
    (a b c d : Fin 8) :
    getSym84 t a.val b.val c.val d.val = getSym84 t b.val a.val c.val d.val ∧
    getSym84 t a.val b.val c.val d.val = getSym84 t a.val c.val b.val d.val ∧
    getSym84 t a.val b.val c.val d.val = getSym84 t a.val b.val d.val c.val := by
  have hsp := sym84_sp_of t h
  refine ⟨?_, ?_, ?_⟩
  · by_cases h1 : a.val = b.val
    · rw [h1]
    · by_cases hord : a.val ≤ b.val ∧ b.val ≤ c.val ∧ c.val ≤ d.val
      · have hnot : ¬(b.val ≤ a.val ∧ a.val ≤ c.val ∧ c.val ≤ d.val) := by omega
        exact ((hsp b a c d).2 hnot).1.symm
      · exact ((hsp a b c d).2 hord).1
  · by_cases h1 : b.val = c.val
    · rw [h1]
    · by_cases hord : a.val ≤ b.val ∧ b.val ≤ c.val ∧ c.val ≤ d.val
      · have hnot : ¬(a.val ≤ c.val ∧ c.val ≤ b.val ∧ b.val ≤ d.val) := by omega
        exact ((hsp a c b d).2 hnot).2.1.symm
      · exact ((hsp a b c d).2 hord).2.1
  · by_cases h1 : c.val = d.val
    · rw [h1]
    · by_cases hord : a.val ≤ b.val ∧ b.val ≤ c.val ∧ c.val ≤ d.val
      · have hnot : ¬(a.val ≤ b.val ∧ b.val ≤ d.val ∧ d.val ≤ c.val) := by omega
        exact ((hsp a b d c).2 hnot).2.2.symm
      · exact ((hsp a b c d).2 hord).2.2

private theorem sym84At_sym (k : ℕ) (hk : k ≤ 7) (a b c d : Fin 8) :
    getSym84 (sym84At k) a.val b.val c.val d.val = getSym84 (sym84At k) b.val a.val c.val d.val ∧
    getSym84 (sym84At k) a.val b.val c.val d.val = getSym84 (sym84At k) a.val c.val b.val d.val ∧
    getSym84 (sym84At k) a.val b.val c.val d.val = getSym84 (sym84At k) a.val b.val d.val c.val := by
  interval_cases k
  · simp [sym84At, sym84_0_eq]
  · exact sym84_adj_swaps sym84_1 ok_sym84_sp_1 a b c d
  · exact sym84_adj_swaps sym84_2 ok_sym84_sp_2 a b c d
  · exact sym84_adj_swaps sym84_3 ok_sym84_sp_3 a b c d
  · exact sym84_adj_swaps sym84_4 ok_sym84_sp_4 a b c d
  · exact sym84_adj_swaps sym84_5 ok_sym84_sp_5 a b c d
  · exact sym84_adj_swaps sym84_6 ok_sym84_sp_6 a b c d
  · exact sym84_adj_swaps sym84_7 ok_sym84_sp_7 a b c d

private theorem sym162At_sym (k : ℕ) (hk : k ≤ 7) (a b : Fin 16) :
    getSym162 (sym162At k) a.val b.val = getSym162 (sym162At k) b.val a.val := by
  have hof : ∀ t, checkO162Sym t = true → getSym162 t a.val b.val = getSym162 t b.val a.val := by
    intro t ht
    simp only [checkO162Sym, List.all_eq_true, List.mem_range, Nat.beq_eq] at ht
    exact ht a.val a.isLt b.val b.isLt
  interval_cases k
  · simp [sym162At, sym162_0_eq]
  · exact hof sym162_1 ok_sym162_sp_1
  · exact hof sym162_2 ok_sym162_sp_2
  · exact hof sym162_3 ok_sym162_sp_3
  · exact hof sym162_4 ok_sym162_sp_4
  · exact hof sym162_5 ok_sym162_sp_5
  · exact hof sym162_6 ok_sym162_sp_6
  · exact hof sym162_7 ok_sym162_sp_7

private theorem tagDigit5_lsb (db dc u : Fin 4) (s : Fin 8) :
    tagDigit5 db.val dc.val u.val s.val % 2 = (db.val + dc.val + pop3 s.val) % 2 := by
  revert db dc u s; decide +kernel

private theorem xor3_eq_parity (t0 t1 t2 t3 : Fin 4) (h : xor3 (xor3 t0.val t1.val) t2.val = t3.val) :
    (t0.val % 2 + t1.val % 2 + t2.val % 2 + t3.val % 2) % 2 = 0 := by
  revert t0 t1 t2 t3 h; decide +kernel

private theorem pop3_xor4_parity (a b c d : Fin 8) :
    pop3 (xor3 (xor3 a.val b.val) (xor3 c.val d.val)) % 2 =
      (pop3 a.val + pop3 b.val + pop3 c.val + pop3 d.val) % 2 := by
  revert a b c d; decide +kernel

private theorem xor3_swap01 (t0 t1 t2 t3 : Fin 4) :
    (xor3 (xor3 t0.val t1.val) t2.val = t3.val) ↔ (xor3 (xor3 t1.val t0.val) t2.val = t3.val) := by
  revert t0 t1 t2 t3; decide +kernel

private theorem xor3_swap12 (t0 t1 t2 t3 : Fin 4) :
    (xor3 (xor3 t0.val t1.val) t2.val = t3.val) ↔ (xor3 (xor3 t0.val t2.val) t1.val = t3.val) := by
  revert t0 t1 t2 t3; decide +kernel

private theorem xor3_swap23 (t0 t1 t2 t3 : Fin 4) :
    (xor3 (xor3 t0.val t1.val) t2.val = t3.val) ↔ (xor3 (xor3 t0.val t1.val) t3.val = t2.val) := by
  revert t0 t1 t2 t3; decide +kernel

/-- Exact `k`-digit `Sym^4` (`r = 2 + loop`) count over `(qb, u0, u1, u2, u3) ∈ (range (4^k))^5`. -/
private def count5 : ℕ → ℕ → Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℕ
  | 0, _, _, _, _, _ => 1
  | k + 1, qc, a, b, c, d =>
    ∑ db : Fin 4, ∑ u0 : Fin 4, ∑ u1 : Fin 4, ∑ u2 : Fin 4, ∑ u3 : Fin 4,
      if xor3 (xor3 (tagDigit5 db.val (qc % 4) u0.val a.val)
                    (tagDigit5 db.val (qc % 4) u1.val b.val))
              (tagDigit5 db.val (qc % 4) u2.val c.val) =
         tagDigit5 db.val (qc % 4) u3.val d.val then
        count5 k (qc / 4)
          ⟨nextState5 db.val (qc % 4) u0.val a.val, nextState5_lt db ⟨qc % 4, Nat.mod_lt _ (by decide)⟩ u0 a⟩
          ⟨nextState5 db.val (qc % 4) u1.val b.val, nextState5_lt db ⟨qc % 4, Nat.mod_lt _ (by decide)⟩ u1 b⟩
          ⟨nextState5 db.val (qc % 4) u2.val c.val, nextState5_lt db ⟨qc % 4, Nat.mod_lt _ (by decide)⟩ u2 c⟩
          ⟨nextState5 db.val (qc % 4) u3.val d.val, nextState5_lt db ⟨qc % 4, Nat.mod_lt _ (by decide)⟩ u3 d⟩
      else 0

/-- Exact `k`-digit `Sym^2` (`r = 3 + loop`) count over `(qb, u0, u1) ∈ (range (4^k))^3`. -/
private def countR3L : ℕ → ℕ → ℕ → Fin 16 → Fin 16 → ℕ
  | 0, _, _, _, _ => 1
  | k + 1, qc, qd, a, b =>
    ∑ db : Fin 4, ∑ u0 : Fin 4, ∑ u1 : Fin 4,
      if tagDigitR3L db.val (qc % 4) (qd % 4) u0.val a.val =
         tagDigitR3L db.val (qc % 4) (qd % 4) u1.val b.val then
        countR3L k (qc / 4) (qd / 4)
          ⟨nextStateR3L db.val (qc % 4) (qd % 4) u0.val a.val,
            nextStateR3L_lt db ⟨qc % 4, Nat.mod_lt _ (by decide)⟩ ⟨qd % 4, Nat.mod_lt _ (by decide)⟩ u0 a⟩
          ⟨nextStateR3L db.val (qc % 4) (qd % 4) u1.val b.val,
            nextStateR3L_lt db ⟨qc % 4, Nat.mod_lt _ (by decide)⟩ ⟨qd % 4, Nat.mod_lt _ (by decide)⟩ u1 b⟩
      else 0

private theorem mem_states170Gen (a b c d : Fin 8)
    (hord : a.val ≤ b.val ∧ b.val ≤ c.val ∧ c.val ≤ d.val)
    (heven : pop3 (xor3 (xor3 a.val b.val) (xor3 c.val d.val)) % 2 = 0) :
    (a.val, b.val, c.val, d.val) ∈ litStates170 := by
  rw [listEqT4_true _ _ ok_st170]
  unfold states170Gen
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, Nat.beq_eq,
    Prod.mk.injEq]
  refine ⟨a.val, a.isLt, b.val, ⟨b.val - a.val, by omega, by omega⟩,
    c.val, ⟨c.val - b.val, by omega, by omega⟩,
    d.val, ⟨⟨d.val - c.val, by omega, by omega⟩, heven⟩, rfl, rfl, rfl, rfl⟩

private theorem mem_pairs136Gen (a b : Fin 16) (hord : a.val ≤ b.val) :
    (a.val, b.val) ∈ litPairs136 := by
  rw [listEqT2_true _ _ ok_p136]
  unfold pairs136Gen
  simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  have ha := a.isLt; have hb := b.isLt
  exact ⟨a.val, ha, b.val, ⟨b.val - a.val, by omega, by omega⟩, rfl, rfl⟩

private theorem checkStep170_mem (tr : O4 (O4 (O8 (O4 (List ℕ))))) (prev next : O8 (O8 (O8 (O8 ℕ))))
    (st : List (ℕ × ℕ × ℕ × ℕ)) (h : checkStep170 tr prev next st = true)
    (dc : Fin 4) {a b c d : ℕ} (hmem : (a, b, c, d) ∈ st) :
    evalRowO84 (o4Get tr dc.val) prev a b c d ≤ getSym84 next a b c d := by
  unfold checkStep170 at h
  dsimp only at h
  induction st with
  | nil => cases hmem
  | cons p tl ih =>
    rcases p with ⟨a', b', c', d'⟩
    simp only [checkStep170.go, Bool.and_eq_true, Nat.ble_eq] at h
    rcases List.mem_cons.mp hmem with hhead | htl
    · simp only [Prod.mk.injEq] at hhead
      rcases hhead with ⟨rfl, rfl, rfl, rfl⟩
      fin_cases dc
      · exact h.1.1.1.1
      · exact h.1.1.1.2
      · exact h.1.1.2
      · exact h.1.2
    · exact ih h.2 htl

private theorem checkStep136_mem (tr : O4 (O4 (O4 (O16 (O4 (List ℕ)))))) (prev next : O16 (O16 ℕ))
    (ps : List (ℕ × ℕ)) (h : checkStep136 tr prev next ps = true)
    (dc dd : Fin 4) {a b : ℕ} (hmem : (a, b) ∈ ps) :
    evalRowO162 (o4Get (o4Get tr dc.val) dd.val) prev a b ≤ getSym162 next a b := by
  unfold checkStep136 at h
  induction ps with
  | nil => cases hmem
  | cons p tl ih =>
    rcases p with ⟨a', b'⟩
    simp only [checkStep136.go, Bool.and_eq_true, Nat.ble_eq] at h
    rcases List.mem_cons.mp hmem with hhead | htl
    · simp only [Prod.mk.injEq] at hhead
      rcases hhead with ⟨rfl, rfl⟩
      fin_cases dc <;> fin_cases dd
      · exact h.1.1.1.1.1.1.1
      · exact h.1.1.1.1.1.1.2
      · exact h.1.1.1.1.1.2
      · exact h.1.1.1.1.2
      · exact h.1.1.1.2.1.1.1
      · exact h.1.1.1.2.1.1.2
      · exact h.1.1.1.2.1.2
      · exact h.1.1.1.2.2
      · exact h.1.1.2.1.1.1
      · exact h.1.1.2.1.1.2
      · exact h.1.1.2.1.2
      · exact h.1.1.2.2
      · exact h.1.2.1.1.1
      · exact h.1.2.1.1.2
      · exact h.1.2.1.2
      · exact h.1.2.2
    · exact ih h.2 htl

private theorem evalRowO84_sym (dc : Fin 4) (k : ℕ) (hk : k ≤ 7) (a b c d : Fin 8) :
    evalRowO84 (o4Get litTrans5 dc.val) (sym84At k) a.val b.val c.val d.val =
      evalRowO84 (o4Get litTrans5 dc.val) (sym84At k) b.val a.val c.val d.val ∧
    evalRowO84 (o4Get litTrans5 dc.val) (sym84At k) a.val b.val c.val d.val =
      evalRowO84 (o4Get litTrans5 dc.val) (sym84At k) a.val c.val b.val d.val ∧
    evalRowO84 (o4Get litTrans5 dc.val) (sym84At k) a.val b.val c.val d.val =
      evalRowO84 (o4Get litTrans5 dc.val) (sym84At k) a.val b.val d.val c.val := by
  have hsym := sym84At_sym k hk
  refine ⟨?_, ?_, ?_⟩
  · rw [evalRowO84_eq, evalRowO84_eq]
    refine Finset.sum_congr rfl fun db _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u0 _ => Finset.sum_congr rfl fun u1 _ =>
      Finset.sum_congr rfl fun u2 _ => Finset.sum_congr rfl fun u3 _ => ?_
    have hsw := xor3_swap01
      ⟨tagDigit5 db.val dc.val u1.val a.val, tagDigit5_lt _ _ _ _⟩
      ⟨tagDigit5 db.val dc.val u0.val b.val, tagDigit5_lt _ _ _ _⟩
      ⟨tagDigit5 db.val dc.val u2.val c.val, tagDigit5_lt _ _ _ _⟩
      ⟨tagDigit5 db.val dc.val u3.val d.val, tagDigit5_lt _ _ _ _⟩
    dsimp only at hsw
    have hs := (hsym ⟨nextState5 db.val dc.val u1.val a.val, nextState5_lt db dc u1 a⟩
                     ⟨nextState5 db.val dc.val u0.val b.val, nextState5_lt db dc u0 b⟩
                     ⟨nextState5 db.val dc.val u2.val c.val, nextState5_lt db dc u2 c⟩
                     ⟨nextState5 db.val dc.val u3.val d.val, nextState5_lt db dc u3 d⟩).1
    dsimp only at hs
    by_cases hcond : xor3 (xor3 (tagDigit5 db.val dc.val u1.val a.val) (tagDigit5 db.val dc.val u0.val b.val))
        (tagDigit5 db.val dc.val u2.val c.val) = tagDigit5 db.val dc.val u3.val d.val
    · simp only [hcond, hsw.mp hcond, ↓reduceIte, hs]
    · simp only [hcond, mt hsw.mpr hcond, ↓reduceIte]
  · rw [evalRowO84_eq, evalRowO84_eq]
    refine Finset.sum_congr rfl fun db _ => Finset.sum_congr rfl fun u0 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun u2 _ =>
      Finset.sum_congr rfl fun u3 _ => ?_
    have hsw := xor3_swap12
      ⟨tagDigit5 db.val dc.val u0.val a.val, tagDigit5_lt _ _ _ _⟩
      ⟨tagDigit5 db.val dc.val u2.val b.val, tagDigit5_lt _ _ _ _⟩
      ⟨tagDigit5 db.val dc.val u1.val c.val, tagDigit5_lt _ _ _ _⟩
      ⟨tagDigit5 db.val dc.val u3.val d.val, tagDigit5_lt _ _ _ _⟩
    dsimp only at hsw
    have hs := (hsym ⟨nextState5 db.val dc.val u0.val a.val, nextState5_lt db dc u0 a⟩
                     ⟨nextState5 db.val dc.val u2.val b.val, nextState5_lt db dc u2 b⟩
                     ⟨nextState5 db.val dc.val u1.val c.val, nextState5_lt db dc u1 c⟩
                     ⟨nextState5 db.val dc.val u3.val d.val, nextState5_lt db dc u3 d⟩).2.1
    dsimp only at hs
    by_cases hcond : xor3 (xor3 (tagDigit5 db.val dc.val u0.val a.val) (tagDigit5 db.val dc.val u2.val b.val))
        (tagDigit5 db.val dc.val u1.val c.val) = tagDigit5 db.val dc.val u3.val d.val
    · simp only [hcond, hsw.mp hcond, ↓reduceIte, hs]
    · simp only [hcond, mt hsw.mpr hcond, ↓reduceIte]
  · rw [evalRowO84_eq, evalRowO84_eq]
    refine Finset.sum_congr rfl fun db _ => Finset.sum_congr rfl fun u0 _ => Finset.sum_congr rfl fun u1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u2 _ => Finset.sum_congr rfl fun u3 _ => ?_
    have hsw := xor3_swap23
      ⟨tagDigit5 db.val dc.val u0.val a.val, tagDigit5_lt _ _ _ _⟩
      ⟨tagDigit5 db.val dc.val u1.val b.val, tagDigit5_lt _ _ _ _⟩
      ⟨tagDigit5 db.val dc.val u3.val c.val, tagDigit5_lt _ _ _ _⟩
      ⟨tagDigit5 db.val dc.val u2.val d.val, tagDigit5_lt _ _ _ _⟩
    dsimp only at hsw
    have hs := (hsym ⟨nextState5 db.val dc.val u0.val a.val, nextState5_lt db dc u0 a⟩
                     ⟨nextState5 db.val dc.val u1.val b.val, nextState5_lt db dc u1 b⟩
                     ⟨nextState5 db.val dc.val u3.val c.val, nextState5_lt db dc u3 c⟩
                     ⟨nextState5 db.val dc.val u2.val d.val, nextState5_lt db dc u2 d⟩).2.2
    dsimp only at hs
    by_cases hcond : xor3 (xor3 (tagDigit5 db.val dc.val u0.val a.val) (tagDigit5 db.val dc.val u1.val b.val))
        (tagDigit5 db.val dc.val u3.val c.val) = tagDigit5 db.val dc.val u2.val d.val
    · simp only [hcond, hsw.mp hcond, ↓reduceIte, hs]
    · simp only [hcond, mt hsw.mpr hcond, ↓reduceIte]

private theorem evalRowO84_odd_zero (dc : Fin 4) (tv : O8 (O8 (O8 (O8 ℕ)))) (a b c d : Fin 8)
    (hodd : pop3 (xor3 (xor3 a.val b.val) (xor3 c.val d.val)) % 2 ≠ 0) :
    evalRowO84 (o4Get litTrans5 dc.val) tv a.val b.val c.val d.val = 0 := by
  rw [evalRowO84_eq]
  refine Finset.sum_eq_zero fun db _ => Finset.sum_eq_zero fun u0 _ =>
    Finset.sum_eq_zero fun u1 _ => Finset.sum_eq_zero fun u2 _ => Finset.sum_eq_zero fun u3 _ => ?_
  have hnot : ¬(xor3 (xor3 (tagDigit5 db.val dc.val u0.val a.val) (tagDigit5 db.val dc.val u1.val b.val))
      (tagDigit5 db.val dc.val u2.val c.val) = tagDigit5 db.val dc.val u3.val d.val) := by
    intro heq
    have hp := xor3_eq_parity
      ⟨tagDigit5 db.val dc.val u0.val a.val, tagDigit5_lt _ _ _ _⟩
      ⟨tagDigit5 db.val dc.val u1.val b.val, tagDigit5_lt _ _ _ _⟩
      ⟨tagDigit5 db.val dc.val u2.val c.val, tagDigit5_lt _ _ _ _⟩
      ⟨tagDigit5 db.val dc.val u3.val d.val, tagDigit5_lt _ _ _ _⟩ heq
    dsimp only at hp
    rw [tagDigit5_lsb db dc u0 a, tagDigit5_lsb db dc u1 b,
        tagDigit5_lsb db dc u2 c, tagDigit5_lsb db dc u3 d] at hp
    have h4 := pop3_xor4_parity a b c d
    omega
  simp only [hnot, ↓reduceIte]

private theorem sort4_pred (P : Fin 8 → Fin 8 → Fin 8 → Fin 8 → Prop)
    (h01 : ∀ a b c d, P a b c d → P b a c d)
    (h12 : ∀ a b c d, P a b c d → P a c b d)
    (h23 : ∀ a b c d, P a b c d → P a b d c)
    (hord : ∀ a b c d : Fin 8, a.val ≤ b.val → b.val ≤ c.val → c.val ≤ d.val → P a b c d)
    (a b c d : Fin 8) : P a b c d := by
  have step1 : ∀ x y z w : Fin 8, y.val ≤ z.val → z.val ≤ w.val → P x y z w := by
    intro x y z w hyz hzw
    by_cases h1 : x.val ≤ y.val
    · exact hord x y z w h1 hyz hzw
    · apply h01
      by_cases h2 : x.val ≤ z.val
      · exact hord y x z w (by omega) h2 hzw
      · apply h12
        by_cases h3 : x.val ≤ w.val
        · exact hord y z x w hyz (by omega) h3
        · exact h23 _ _ _ _ (hord y z w x hyz hzw (by omega))
  have step2 : ∀ x y z w : Fin 8, z.val ≤ w.val → P x y z w := by
    intro x y z w hzw
    by_cases h1 : y.val ≤ z.val
    · exact step1 x y z w h1 hzw
    · apply h12
      by_cases h2 : y.val ≤ w.val
      · exact step1 x z y w (by omega) h2
      · exact h23 _ _ _ _ (step1 x z w y hzw (by omega))
  by_cases h1 : c.val ≤ d.val
  · exact step2 a b c d h1
  · exact h23 _ _ _ _ (step2 a b d c (by omega))

private theorem evalRowO84_le_sym84 (k : ℕ) (hk : k < 7) (dc : Fin 4) (a b c d : Fin 8) :
    evalRowO84 (o4Get litTrans5 dc.val) (sym84At k) a.val b.val c.val d.val ≤
      getSym84 (sym84At (k + 1)) a.val b.val c.val d.val := by
  let P (a b c d : Fin 8) : Prop :=
    evalRowO84 (o4Get litTrans5 dc.val) (sym84At k) a.val b.val c.val d.val ≤
      getSym84 (sym84At (k + 1)) a.val b.val c.val d.val
  change P a b c d
  refine sort4_pred P ?_ ?_ ?_ ?_ a b c d
  · intro x y z w h
    unfold P at h ⊢
    rw [(evalRowO84_sym dc k (by omega) y x z w).1, (sym84At_sym (k + 1) (by omega) y x z w).1]; exact h
  · intro x y z w h
    unfold P at h ⊢
    rw [(evalRowO84_sym dc k (by omega) x z y w).2.1, (sym84At_sym (k + 1) (by omega) x z y w).2.1]; exact h
  · intro x y z w h
    unfold P at h ⊢
    rw [(evalRowO84_sym dc k (by omega) x y w z).2.2, (sym84At_sym (k + 1) (by omega) x y w z).2.2]; exact h
  · intro x y z w hxy hyz hzw
    unfold P
    by_cases hev : pop3 (xor3 (xor3 x.val y.val) (xor3 z.val w.val)) % 2 = 0
    · have hmem := mem_states170Gen x y z w ⟨hxy, hyz, hzw⟩ hev
      interval_cases k
      · exact checkStep170_mem litTrans5 sym84_0 sym84_1 litStates170 ok_c5_0 dc hmem
      · exact checkStep170_mem litTrans5 sym84_1 sym84_2 litStates170 ok_c5_1 dc hmem
      · exact checkStep170_mem litTrans5 sym84_2 sym84_3 litStates170 ok_c5_2 dc hmem
      · exact checkStep170_mem litTrans5 sym84_3 sym84_4 litStates170 ok_c5_3 dc hmem
      · exact checkStep170_mem litTrans5 sym84_4 sym84_5 litStates170 ok_c5_4 dc hmem
      · exact checkStep170_mem litTrans5 sym84_5 sym84_6 litStates170 ok_c5_5 dc hmem
      · exact checkStep170_mem litTrans5 sym84_6 sym84_7 litStates170 ok_c5_6 dc hmem
    · rw [evalRowO84_odd_zero dc _ x y z w hev]; exact Nat.zero_le _

private theorem evalRowO162_le_sym162 (k : ℕ) (hk : k < 7) (dc dd : Fin 4) (a b : Fin 16) :
    evalRowO162 (o4Get (o4Get litTransR3L dc.val) dd.val) (sym162At k) a.val b.val ≤
      getSym162 (sym162At (k + 1)) a.val b.val := by
  have hord : ∀ x y : Fin 16, x.val ≤ y.val →
      evalRowO162 (o4Get (o4Get litTransR3L dc.val) dd.val) (sym162At k) x.val y.val ≤
        getSym162 (sym162At (k + 1)) x.val y.val := by
    intro x y hxy
    have hmem := mem_pairs136Gen x y hxy
    interval_cases k
    · exact checkStep136_mem litTransR3L sym162_0 sym162_1 litPairs136 ok_r3l_0 dc dd hmem
    · exact checkStep136_mem litTransR3L sym162_1 sym162_2 litPairs136 ok_r3l_1 dc dd hmem
    · exact checkStep136_mem litTransR3L sym162_2 sym162_3 litPairs136 ok_r3l_2 dc dd hmem
    · exact checkStep136_mem litTransR3L sym162_3 sym162_4 litPairs136 ok_r3l_3 dc dd hmem
    · exact checkStep136_mem litTransR3L sym162_4 sym162_5 litPairs136 ok_r3l_4 dc dd hmem
    · exact checkStep136_mem litTransR3L sym162_5 sym162_6 litPairs136 ok_r3l_5 dc dd hmem
    · exact checkStep136_mem litTransR3L sym162_6 sym162_7 litPairs136 ok_r3l_6 dc dd hmem
  by_cases hab : a.val ≤ b.val
  · exact hord a b hab
  · have hsym_ev :
        evalRowO162 (o4Get (o4Get litTransR3L dc.val) dd.val) (sym162At k) a.val b.val =
        evalRowO162 (o4Get (o4Get litTransR3L dc.val) dd.val) (sym162At k) b.val a.val := by
      rw [evalRowO162_eq, evalRowO162_eq]
      refine Finset.sum_congr rfl fun db _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u0 _ => Finset.sum_congr rfl fun u1 _ => ?_
      have hs := sym162At_sym k (by omega)
        ⟨nextStateR3L db.val dc.val dd.val u1.val a.val, nextStateR3L_lt db dc dd u1 a⟩
        ⟨nextStateR3L db.val dc.val dd.val u0.val b.val, nextStateR3L_lt db dc dd u0 b⟩
      dsimp only at hs
      by_cases hcond : tagDigitR3L db.val dc.val dd.val u1.val a.val = tagDigitR3L db.val dc.val dd.val u0.val b.val
      · simp only [hcond, ↓reduceIte, hs]
      · have hcond' : ¬(tagDigitR3L db.val dc.val dd.val u0.val b.val = tagDigitR3L db.val dc.val dd.val u1.val a.val) :=
          fun h => hcond h.symm
        simp only [hcond, hcond', ↓reduceIte]
    rw [hsym_ev, sym162At_sym (k + 1) (by omega) a b]
    exact hord b a (by omega)

private theorem count5_le_sym84 : ∀ (k : ℕ) (_ : k ≤ 7) (qc : ℕ) (a b c d : Fin 8),
    count5 k qc a b c d ≤ getSym84 (sym84At k) a.val b.val c.val d.val
  | 0, _, _, a, b, c, d => by simp [count5, sym84At, sym84_0_eq]
  | k + 1, hk, qc, a, b, c, d => by
    have hstep : count5 (k + 1) qc a b c d ≤
        evalRowO84 (o4Get litTrans5 (qc % 4)) (sym84At k) a.val b.val c.val d.val := by
      let dc : Fin 4 := ⟨qc % 4, Nat.mod_lt _ (by decide)⟩
      change count5 (k + 1) qc a b c d ≤ evalRowO84 (o4Get litTrans5 dc.val) (sym84At k) a.val b.val c.val d.val
      rw [evalRowO84_eq]
      unfold count5
      refine Finset.sum_le_sum fun db _ => Finset.sum_le_sum fun u0 _ =>
        Finset.sum_le_sum fun u1 _ => Finset.sum_le_sum fun u2 _ => Finset.sum_le_sum fun u3 _ => ?_
      split_ifs
      · exact count5_le_sym84 k (by omega) (qc / 4) _ _ _ _
      · exact le_rfl
    exact hstep.trans (evalRowO84_le_sym84 k (by omega) ⟨qc % 4, Nat.mod_lt _ (by decide)⟩ a b c d)

private theorem countR3L_le_sym162 : ∀ (k : ℕ) (_ : k ≤ 7) (qc qd : ℕ) (a b : Fin 16),
    countR3L k qc qd a b ≤ getSym162 (sym162At k) a.val b.val
  | 0, _, _, _, a, b => by simp [countR3L, sym162At, sym162_0_eq]
  | k + 1, hk, qc, qd, a, b => by
    have hstep : countR3L (k + 1) qc qd a b ≤
        evalRowO162 (o4Get (o4Get litTransR3L (qc % 4)) (qd % 4)) (sym162At k) a.val b.val := by
      let dc : Fin 4 := ⟨qc % 4, Nat.mod_lt _ (by decide)⟩
      let dd : Fin 4 := ⟨qd % 4, Nat.mod_lt _ (by decide)⟩
      change countR3L (k + 1) qc qd a b ≤
        evalRowO162 (o4Get (o4Get litTransR3L dc.val) dd.val) (sym162At k) a.val b.val
      rw [evalRowO162_eq]
      unfold countR3L
      refine Finset.sum_le_sum fun db _ => Finset.sum_le_sum fun u0 _ => Finset.sum_le_sum fun u1 _ => ?_
      split_ifs
      · exact countR3L_le_sym162 k (by omega) (qc / 4) (qd / 4) _ _
      · exact le_rfl
    exact hstep.trans (evalRowO162_le_sym162 k (by omega)
      ⟨qc % 4, Nat.mod_lt _ (by decide)⟩ ⟨qd % 4, Nat.mod_lt _ (by decide)⟩ a b)

/-- Link `digTagB` and `xor3` with `digTag` and `ZMod 2` addition. -/
private theorem pack2_digTag (d : Fin 4) : (pack2 (digTag d)).val = digTagB d.val := by
  fin_cases d <;> decide

private theorem pack2_add (f g : Bool → ZMod 2) : (pack2 (f + g)).val = xor3 (pack2 f).val (pack2 g).val := by
  have h1 : ∀ a b c d : ZMod 2,
      (pack2 (fun x => (if x then b else a) + (if x then d else c))).val =
      xor3 (pack2 (fun x => if x then b else a)).val (pack2 (fun x => if x then d else c)).val := by
    decide
  have hf : f = fun x => if x then f true else f false := by funext x; cases x <;> rfl
  have hg : g = fun x => if x then g true else g false := by funext x; cases x <;> rfl
  conv_lhs => rw [hf, hg]
  conv_rhs => rw [hf, hg]
  exact h1 (f false) (f true) (g false) (g true)

private theorem pack2_eq_iff (f g : Bool → ZMod 2) : f = g ↔ (pack2 f).val = (pack2 g).val := by
  constructor
  · intro h; rw [h]
  · intro h
    have heq : pack2 f = pack2 g := Fin.ext h
    have h1 := congrArg unpack2 heq
    rw [unpack2_pack2, unpack2_pack2] at h1
    exact h1

private theorem sum_range_pow4_split (k : ℕ) (f : ℕ → ℕ) :
    (∑ x ∈ Finset.range (4 ^ (k + 1)), f x) = ∑ d : Fin 4, ∑ x' ∈ Finset.range (4 ^ k), f (d.val + 4 * x') := by
  have hbij : Finset.range (4 ^ (k + 1)) =
      (Finset.univ ×ˢ Finset.range (4 ^ k) : Finset (Fin 4 × ℕ)).image (fun p => p.1.val + 4 * p.2) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and]
    constructor
    · intro hx
      refine ⟨(⟨x % 4, Nat.mod_lt _ (by decide)⟩, x / 4), ?_, by dsimp only; omega⟩
      rw [pow_succ'] at hx; omega
    · rintro ⟨⟨d, x'⟩, hx', rfl⟩
      have := d.isLt; rw [pow_succ']; omega
  rw [hbij, Finset.sum_image (fun ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h => by
    dsimp only at h; have := a1.isLt; have := a2.isLt
    exact Prod.ext (Fin.ext (by dsimp only; omega)) (by dsimp only; omega)), Finset.sum_product]

private def tag5At (qb qc u : ℕ) (s : Fin 8) (r : ℕ) : ℕ :=
  xor3 (xor3 (digTagB (((u + qb + s.val % 2) / 4 ^ r) % 4))
             (digTagB (((u + qc + (s.val / 2) % 2) / 4 ^ r) % 4)))
       (digTagB (((2 * u + (s.val / 4) % 2) / 4 ^ r) % 4))

private def tagR3LAt (qb qc qd u : ℕ) (s : Fin 16) (r : ℕ) : ℕ :=
  xor3 (xor3 (digTagB (((u + qb + s.val % 2) / 4 ^ r) % 4))
             (digTagB (((u + qc + (s.val / 2) % 2) / 4 ^ r) % 4)))
       (xor3 (digTagB (((u + qd + (s.val / 4) % 2) / 4 ^ r) % 4))
             (digTagB (((2 * u + (s.val / 8) % 2) / 4 ^ r) % 4)))

private theorem count5_eq_sum_range : ∀ (k qc : ℕ) (a b c d : Fin 8),
    count5 k qc a b c d =
      ∑ qb ∈ Finset.range (4 ^ k), ∑ u0 ∈ Finset.range (4 ^ k), ∑ u1 ∈ Finset.range (4 ^ k),
        ∑ u2 ∈ Finset.range (4 ^ k), ∑ u3 ∈ Finset.range (4 ^ k),
          if ∀ r : Fin k,
            xor3 (xor3 (tag5At qb qc u0 a r.val) (tag5At qb qc u1 b r.val)) (tag5At qb qc u2 c r.val) =
              tag5At qb qc u3 d r.val then 1 else 0
  | 0, qc, a, b, c, d => by simp [count5]
  | k + 1, qc, a, b, c, d => by
    unfold count5
    simp_rw [count5_eq_sum_range k (qc / 4)]
    rw [sum_range_pow4_split k]
    refine Finset.sum_congr rfl fun db _ => ?_
    simp_rw [sum_range_pow4_split k]
    rw [Finset.sum_comm (s := Finset.range (4 ^ k)) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun u0d _ => ?_
    trans ∑ u1d : Fin 4, ∑ u2d : Fin 4, ∑ u3d : Fin 4,
        ∑ qb' ∈ Finset.range (4 ^ k), ∑ u0' ∈ Finset.range (4 ^ k), ∑ u1' ∈ Finset.range (4 ^ k),
          ∑ u2' ∈ Finset.range (4 ^ k), ∑ u3' ∈ Finset.range (4 ^ k),
            if ∀ r : Fin (k + 1),
              xor3 (xor3 (tag5At (db.val + 4 * qb') qc (u0d.val + 4 * u0') a r.val)
                         (tag5At (db.val + 4 * qb') qc (u1d.val + 4 * u1') b r.val))
                   (tag5At (db.val + 4 * qb') qc (u2d.val + 4 * u2') c r.val) =
              tag5At (db.val + 4 * qb') qc (u3d.val + 4 * u3') d r.val then 1 else 0
    · refine Finset.sum_congr rfl fun u1d _ => Finset.sum_congr rfl fun u2d _ => Finset.sum_congr rfl fun u3d _ => ?_
      have h0 : ∀ (u' qb' : ℕ) (u_d : Fin 4) (s : Fin 8),
          tag5At (db.val + 4 * qb') qc (u_d.val + 4 * u') s 0 = tagDigit5 db.val (qc % 4) u_d.val s.val := by
        intro u' qb' u_d s
        unfold tag5At tagDigit5
        simp only [pow_zero, Nat.div_one]
        have h1 : (u_d.val + 4 * u' + (db.val + 4 * qb') + s.val % 2) % 4 = (u_d.val + db.val + s.val % 2) % 4 := by omega
        have h2 : (u_d.val + 4 * u' + qc + s.val / 2 % 2) % 4 = (u_d.val + qc % 4 + s.val / 2 % 2) % 4 := by omega
        have h3 : (2 * (u_d.val + 4 * u') + s.val / 4 % 2) % 4 = (2 * u_d.val + s.val / 4 % 2) % 4 := by omega
        rw [h1, h2, h3]
      have hsucc : ∀ (u' qb' : ℕ) (u_d : Fin 4) (s : Fin 8) (r : ℕ),
          tag5At (db.val + 4 * qb') qc (u_d.val + 4 * u') s (r + 1) =
          tag5At qb' (qc / 4) u' ⟨nextState5 db.val (qc % 4) u_d.val s.val,
            nextState5_lt db ⟨qc % 4, Nat.mod_lt _ (by decide)⟩ u_d s⟩ r := by
        intro u' qb' u_d s r
        unfold tag5At nextState5
        simp only [pow_succ', ← Nat.div_div_eq_div_mul]
        have hdb := db.isLt; have hud := u_d.isLt; have hs := s.isLt
        set c0 := (u_d.val + db.val + s.val % 2) / 4
        set c1 := (u_d.val + qc % 4 + s.val / 2 % 2) / 4
        set c2 := (2 * u_d.val + s.val / 4 % 2) / 4
        have hc0 : c0 < 2 := by omega
        have hc1 : c1 < 2 := by omega
        have hc2 : c2 < 2 := by omega
        have hbits3 : ∀ b0 b1 b2 : ℕ, b0 < 2 → b1 < 2 → b2 < 2 →
            (b0 + 2 * b1 + 4 * b2) % 2 = b0 ∧ (b0 + 2 * b1 + 4 * b2) / 2 % 2 = b1 ∧
            (b0 + 2 * b1 + 4 * b2) / 4 % 2 = b2 := fun _ _ _ _ _ _ => by omega
        obtain ⟨hb0, hb1, hb2⟩ := hbits3 c0 c1 c2 hc0 hc1 hc2
        rw [hb0, hb1, hb2]
        have h1 : (u_d.val + 4 * u' + (db.val + 4 * qb') + s.val % 2) / 4 = u' + qb' + c0 := by
          dsimp only [c0]; omega
        have h2 : (u_d.val + 4 * u' + qc + s.val / 2 % 2) / 4 = u' + qc / 4 + c1 := by
          dsimp only [c1]; omega
        have h3 : (2 * (u_d.val + 4 * u') + s.val / 4 % 2) / 4 = 2 * u' + c2 := by
          dsimp only [c2]; omega
        rw [h1, h2, h3]
      by_cases hcond : xor3 (xor3 (tagDigit5 db.val (qc % 4) u0d.val a.val) (tagDigit5 db.val (qc % 4) u1d.val b.val))
          (tagDigit5 db.val (qc % 4) u2d.val c.val) = tagDigit5 db.val (qc % 4) u3d.val d.val
      · simp only [hcond, ↓reduceIte]
        let sa : Fin 8 := ⟨nextState5 db.val (qc % 4) u0d.val a.val, nextState5_lt db ⟨qc % 4, Nat.mod_lt _ (by decide)⟩ u0d a⟩
        let sb : Fin 8 := ⟨nextState5 db.val (qc % 4) u1d.val b.val, nextState5_lt db ⟨qc % 4, Nat.mod_lt _ (by decide)⟩ u1d b⟩
        let sc : Fin 8 := ⟨nextState5 db.val (qc % 4) u2d.val c.val, nextState5_lt db ⟨qc % 4, Nat.mod_lt _ (by decide)⟩ u2d c⟩
        let sd : Fin 8 := ⟨nextState5 db.val (qc % 4) u3d.val d.val, nextState5_lt db ⟨qc % 4, Nat.mod_lt _ (by decide)⟩ u3d d⟩
        refine Finset.sum_congr rfl fun qb' _ => Finset.sum_congr rfl fun u0' _ =>
          Finset.sum_congr rfl fun u1' _ => Finset.sum_congr rfl fun u2' _ => Finset.sum_congr rfl fun u3' _ => ?_
        have hiff :
            (∀ r : Fin k, xor3 (xor3 (tag5At qb' (qc / 4) u0' sa r.val) (tag5At qb' (qc / 4) u1' sb r.val))
              (tag5At qb' (qc / 4) u2' sc r.val) = tag5At qb' (qc / 4) u3' sd r.val) ↔
            (∀ r : Fin (k + 1), xor3 (xor3 (tag5At (db.val + 4 * qb') qc (u0d.val + 4 * u0') a r.val)
              (tag5At (db.val + 4 * qb') qc (u1d.val + 4 * u1') b r.val))
              (tag5At (db.val + 4 * qb') qc (u2d.val + 4 * u2') c r.val) =
              tag5At (db.val + 4 * qb') qc (u3d.val + 4 * u3') d r.val) := by
          constructor
          · intro hall r
            refine Fin.cases ?_ (fun r' => ?_) r
            · simp only [Fin.val_zero, h0]; exact hcond
            · simp only [Fin.val_succ, hsucc]; exact hall r'
          · intro hall r'
            have h' := hall r'.succ
            simp only [Fin.val_succ, hsucc] at h'
            exact h'
        change (if ∀ r : Fin k, xor3 (xor3 (tag5At qb' (qc / 4) u0' sa r.val) (tag5At qb' (qc / 4) u1' sb r.val))
            (tag5At qb' (qc / 4) u2' sc r.val) = tag5At qb' (qc / 4) u3' sd r.val then 1 else 0) = _
        simp only [hiff]
      · simp only [hcond, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun qb' _ => Finset.sum_eq_zero fun u0' _ =>
          Finset.sum_eq_zero fun u1' _ => Finset.sum_eq_zero fun u2' _ => Finset.sum_eq_zero fun u3' _ => ?_
        have hnot : ¬(∀ r : Fin (k + 1),
            xor3 (xor3 (tag5At (db.val + 4 * qb') qc (u0d.val + 4 * u0') a r.val)
                       (tag5At (db.val + 4 * qb') qc (u1d.val + 4 * u1') b r.val))
                 (tag5At (db.val + 4 * qb') qc (u2d.val + 4 * u2') c r.val) =
            tag5At (db.val + 4 * qb') qc (u3d.val + 4 * u3') d r.val) := by
          intro hall; have h' := hall 0; simp only [Fin.val_zero, h0] at h'; exact hcond h'
        simp only [hnot, ↓reduceIte]
    · -- Commute `(u1d, u2d, u3d)` out from inside `(qb', u0', u1', u2', u3')`
      symm
      trans ∑ qb' ∈ Finset.range (4 ^ k), ∑ u1d : Fin 4, ∑ u0' ∈ Finset.range (4 ^ k),
          ∑ u1' ∈ Finset.range (4 ^ k), ∑ u2d : Fin 4, ∑ u2' ∈ Finset.range (4 ^ k),
          ∑ u3d : Fin 4, ∑ u3' ∈ Finset.range (4 ^ k),
            if ∀ r : Fin (k + 1),
              xor3 (xor3 (tag5At (db.val + 4 * qb') qc (u0d.val + 4 * u0') a r.val)
                         (tag5At (db.val + 4 * qb') qc (u1d.val + 4 * u1') b r.val))
                   (tag5At (db.val + 4 * qb') qc (u2d.val + 4 * u2') c r.val) =
              tag5At (db.val + 4 * qb') qc (u3d.val + 4 * u3') d r.val then 1 else 0
      · refine Finset.sum_congr rfl fun qb' _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u1d _ => ?_
      trans ∑ qb' ∈ Finset.range (4 ^ k), ∑ u0' ∈ Finset.range (4 ^ k), ∑ u2d : Fin 4,
          ∑ u1' ∈ Finset.range (4 ^ k), ∑ u2' ∈ Finset.range (4 ^ k),
          ∑ u3d : Fin 4, ∑ u3' ∈ Finset.range (4 ^ k),
            if ∀ r : Fin (k + 1),
              xor3 (xor3 (tag5At (db.val + 4 * qb') qc (u0d.val + 4 * u0') a r.val)
                         (tag5At (db.val + 4 * qb') qc (u1d.val + 4 * u1') b r.val))
                   (tag5At (db.val + 4 * qb') qc (u2d.val + 4 * u2') c r.val) =
              tag5At (db.val + 4 * qb') qc (u3d.val + 4 * u3') d r.val then 1 else 0
      · refine Finset.sum_congr rfl fun qb' _ => Finset.sum_congr rfl fun u0' _ => Finset.sum_comm
      trans ∑ qb' ∈ Finset.range (4 ^ k), ∑ u2d : Fin 4, ∑ u0' ∈ Finset.range (4 ^ k),
          ∑ u1' ∈ Finset.range (4 ^ k), ∑ u2' ∈ Finset.range (4 ^ k),
          ∑ u3d : Fin 4, ∑ u3' ∈ Finset.range (4 ^ k),
            if ∀ r : Fin (k + 1),
              xor3 (xor3 (tag5At (db.val + 4 * qb') qc (u0d.val + 4 * u0') a r.val)
                         (tag5At (db.val + 4 * qb') qc (u1d.val + 4 * u1') b r.val))
                   (tag5At (db.val + 4 * qb') qc (u2d.val + 4 * u2') c r.val) =
              tag5At (db.val + 4 * qb') qc (u3d.val + 4 * u3') d r.val then 1 else 0
      · refine Finset.sum_congr rfl fun qb' _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u2d _ => ?_
      trans ∑ qb' ∈ Finset.range (4 ^ k), ∑ u0' ∈ Finset.range (4 ^ k), ∑ u1' ∈ Finset.range (4 ^ k),
          ∑ u3d : Fin 4, ∑ u2' ∈ Finset.range (4 ^ k), ∑ u3' ∈ Finset.range (4 ^ k),
            if ∀ r : Fin (k + 1),
              xor3 (xor3 (tag5At (db.val + 4 * qb') qc (u0d.val + 4 * u0') a r.val)
                         (tag5At (db.val + 4 * qb') qc (u1d.val + 4 * u1') b r.val))
                   (tag5At (db.val + 4 * qb') qc (u2d.val + 4 * u2') c r.val) =
              tag5At (db.val + 4 * qb') qc (u3d.val + 4 * u3') d r.val then 1 else 0
      · refine Finset.sum_congr rfl fun qb' _ => Finset.sum_congr rfl fun u0' _ =>
          Finset.sum_congr rfl fun u1' _ => Finset.sum_comm
      trans ∑ qb' ∈ Finset.range (4 ^ k), ∑ u0' ∈ Finset.range (4 ^ k), ∑ u3d : Fin 4,
          ∑ u1' ∈ Finset.range (4 ^ k), ∑ u2' ∈ Finset.range (4 ^ k), ∑ u3' ∈ Finset.range (4 ^ k),
            if ∀ r : Fin (k + 1),
              xor3 (xor3 (tag5At (db.val + 4 * qb') qc (u0d.val + 4 * u0') a r.val)
                         (tag5At (db.val + 4 * qb') qc (u1d.val + 4 * u1') b r.val))
                   (tag5At (db.val + 4 * qb') qc (u2d.val + 4 * u2') c r.val) =
              tag5At (db.val + 4 * qb') qc (u3d.val + 4 * u3') d r.val then 1 else 0
      · refine Finset.sum_congr rfl fun qb' _ => Finset.sum_congr rfl fun u0' _ => Finset.sum_comm
      trans ∑ qb' ∈ Finset.range (4 ^ k), ∑ u3d : Fin 4, ∑ u0' ∈ Finset.range (4 ^ k),
          ∑ u1' ∈ Finset.range (4 ^ k), ∑ u2' ∈ Finset.range (4 ^ k), ∑ u3' ∈ Finset.range (4 ^ k),
            if ∀ r : Fin (k + 1),
              xor3 (xor3 (tag5At (db.val + 4 * qb') qc (u0d.val + 4 * u0') a r.val)
                         (tag5At (db.val + 4 * qb') qc (u1d.val + 4 * u1') b r.val))
                   (tag5At (db.val + 4 * qb') qc (u2d.val + 4 * u2') c r.val) =
              tag5At (db.val + 4 * qb') qc (u3d.val + 4 * u3') d r.val then 1 else 0
      · refine Finset.sum_congr rfl fun qb' _ => Finset.sum_comm
      exact Finset.sum_comm

private theorem countR3L_eq_sum_range : ∀ (k qc qd : ℕ) (a b : Fin 16),
    countR3L k qc qd a b =
      ∑ qb ∈ Finset.range (4 ^ k), ∑ u0 ∈ Finset.range (4 ^ k), ∑ u1 ∈ Finset.range (4 ^ k),
        if ∀ r : Fin k, tagR3LAt qb qc qd u0 a r.val = tagR3LAt qb qc qd u1 b r.val then 1 else 0
  | 0, qc, qd, a, b => by simp [countR3L]
  | k + 1, qc, qd, a, b => by
    unfold countR3L
    simp_rw [countR3L_eq_sum_range k (qc / 4) (qd / 4)]
    rw [sum_range_pow4_split k]
    refine Finset.sum_congr rfl fun db _ => ?_
    simp_rw [sum_range_pow4_split k]
    rw [Finset.sum_comm (s := Finset.range (4 ^ k)) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun u0d _ => ?_
    trans ∑ u1d : Fin 4, ∑ qb' ∈ Finset.range (4 ^ k), ∑ u0' ∈ Finset.range (4 ^ k), ∑ u1' ∈ Finset.range (4 ^ k),
        if ∀ r : Fin (k + 1),
          tagR3LAt (db.val + 4 * qb') qc qd (u0d.val + 4 * u0') a r.val =
          tagR3LAt (db.val + 4 * qb') qc qd (u1d.val + 4 * u1') b r.val then 1 else 0
    · refine Finset.sum_congr rfl fun u1d _ => ?_
      have h0 : ∀ (u' qb' : ℕ) (u_d : Fin 4) (s : Fin 16),
          tagR3LAt (db.val + 4 * qb') qc qd (u_d.val + 4 * u') s 0 =
            tagDigitR3L db.val (qc % 4) (qd % 4) u_d.val s.val := by
        intro u' qb' u_d s
        unfold tagR3LAt tagDigitR3L
        simp only [pow_zero, Nat.div_one]
        have h1 : (u_d.val + 4 * u' + (db.val + 4 * qb') + s.val % 2) % 4 = (u_d.val + db.val + s.val % 2) % 4 := by omega
        have h2 : (u_d.val + 4 * u' + qc + s.val / 2 % 2) % 4 = (u_d.val + qc % 4 + s.val / 2 % 2) % 4 := by omega
        have h3 : (u_d.val + 4 * u' + qd + s.val / 4 % 2) % 4 = (u_d.val + qd % 4 + s.val / 4 % 2) % 4 := by omega
        have h4 : (2 * (u_d.val + 4 * u') + s.val / 8 % 2) % 4 = (2 * u_d.val + s.val / 8 % 2) % 4 := by omega
        rw [h1, h2, h3, h4]
      have hsucc : ∀ (u' qb' : ℕ) (u_d : Fin 4) (s : Fin 16) (r : ℕ),
          tagR3LAt (db.val + 4 * qb') qc qd (u_d.val + 4 * u') s (r + 1) =
          tagR3LAt qb' (qc / 4) (qd / 4) u' ⟨nextStateR3L db.val (qc % 4) (qd % 4) u_d.val s.val,
            nextStateR3L_lt db ⟨qc % 4, Nat.mod_lt _ (by decide)⟩ ⟨qd % 4, Nat.mod_lt _ (by decide)⟩ u_d s⟩ r := by
        intro u' qb' u_d s r
        unfold tagR3LAt nextStateR3L
        simp only [pow_succ', ← Nat.div_div_eq_div_mul]
        have hdb := db.isLt; have hud := u_d.isLt; have hs := s.isLt
        set c0 := (u_d.val + db.val + s.val % 2) / 4
        set c1 := (u_d.val + qc % 4 + s.val / 2 % 2) / 4
        set c2 := (u_d.val + qd % 4 + s.val / 4 % 2) / 4
        set c3 := (2 * u_d.val + s.val / 8 % 2) / 4
        have hc0 : c0 < 2 := by omega
        have hc1 : c1 < 2 := by omega
        have hc2 : c2 < 2 := by omega
        have hc3 : c3 < 2 := by omega
        have hbits4 : ∀ b0 b1 b2 b3 : ℕ, b0 < 2 → b1 < 2 → b2 < 2 → b3 < 2 →
            (b0 + 2 * b1 + 4 * b2 + 8 * b3) % 2 = b0 ∧ (b0 + 2 * b1 + 4 * b2 + 8 * b3) / 2 % 2 = b1 ∧
            (b0 + 2 * b1 + 4 * b2 + 8 * b3) / 4 % 2 = b2 ∧ (b0 + 2 * b1 + 4 * b2 + 8 * b3) / 8 % 2 = b3 :=
          fun _ _ _ _ _ _ _ _ => by omega
        obtain ⟨hb0, hb1, hb2, hb3⟩ := hbits4 c0 c1 c2 c3 hc0 hc1 hc2 hc3
        rw [hb0, hb1, hb2, hb3]
        have h1 : (u_d.val + 4 * u' + (db.val + 4 * qb') + s.val % 2) / 4 = u' + qb' + c0 := by
          clear c1 c2 c3 hc0 hc1 hc2 hc3 hb0 hb1 hb2 hb3; dsimp only [c0]; omega
        have h2 : (u_d.val + 4 * u' + qc + s.val / 2 % 2) / 4 = u' + qc / 4 + c1 := by
          clear c0 c2 c3 hc0 hc1 hc2 hc3 hb0 hb1 hb2 hb3 h1; dsimp only [c1]; omega
        have h3 : (u_d.val + 4 * u' + qd + s.val / 4 % 2) / 4 = u' + qd / 4 + c2 := by
          clear c0 c1 c3 hc0 hc1 hc2 hc3 hb0 hb1 hb2 hb3 h1 h2; dsimp only [c2]; omega
        have h4 : (2 * (u_d.val + 4 * u') + s.val / 8 % 2) / 4 = 2 * u' + c3 := by
          clear c0 c1 c2 hc0 hc1 hc2 hc3 hb0 hb1 hb2 hb3 h1 h2 h3; dsimp only [c3]; omega
        rw [h1, h2, h3, h4]
      by_cases hcond : tagDigitR3L db.val (qc % 4) (qd % 4) u0d.val a.val =
          tagDigitR3L db.val (qc % 4) (qd % 4) u1d.val b.val
      · simp only [hcond, ↓reduceIte]
        let sa : Fin 16 := ⟨nextStateR3L db.val (qc % 4) (qd % 4) u0d.val a.val,
          nextStateR3L_lt db ⟨qc % 4, Nat.mod_lt _ (by decide)⟩ ⟨qd % 4, Nat.mod_lt _ (by decide)⟩ u0d a⟩
        let sb : Fin 16 := ⟨nextStateR3L db.val (qc % 4) (qd % 4) u1d.val b.val,
          nextStateR3L_lt db ⟨qc % 4, Nat.mod_lt _ (by decide)⟩ ⟨qd % 4, Nat.mod_lt _ (by decide)⟩ u1d b⟩
        refine Finset.sum_congr rfl fun qb' _ => Finset.sum_congr rfl fun u0' _ => Finset.sum_congr rfl fun u1' _ => ?_
        have hiff :
            (∀ r : Fin k, tagR3LAt qb' (qc / 4) (qd / 4) u0' sa r.val = tagR3LAt qb' (qc / 4) (qd / 4) u1' sb r.val) ↔
            (∀ r : Fin (k + 1),
              tagR3LAt (db.val + 4 * qb') qc qd (u0d.val + 4 * u0') a r.val =
              tagR3LAt (db.val + 4 * qb') qc qd (u1d.val + 4 * u1') b r.val) := by
          constructor
          · intro hall r
            refine Fin.cases ?_ (fun r' => ?_) r
            · simp only [Fin.val_zero, h0]; exact hcond
            · simp only [Fin.val_succ, hsucc]; exact hall r'
          · intro hall r'
            have h' := hall r'.succ
            simp only [Fin.val_succ, hsucc] at h'
            exact h'
        change (if ∀ r : Fin k, tagR3LAt qb' (qc / 4) (qd / 4) u0' sa r.val =
            tagR3LAt qb' (qc / 4) (qd / 4) u1' sb r.val then 1 else 0) = _
        simp only [hiff]
      · simp only [hcond, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun qb' _ => Finset.sum_eq_zero fun u0' _ => Finset.sum_eq_zero fun u1' _ => ?_
        have hnot : ¬(∀ r : Fin (k + 1),
            tagR3LAt (db.val + 4 * qb') qc qd (u0d.val + 4 * u0') a r.val =
            tagR3LAt (db.val + 4 * qb') qc qd (u1d.val + 4 * u1') b r.val) := by
          intro hall; have h' := hall 0; simp only [Fin.val_zero, h0] at h'; exact hcond h'
        simp only [hnot, ↓reduceIte]
    · symm
      trans ∑ qb' ∈ Finset.range (4 ^ k), ∑ u1d : Fin 4, ∑ u0' ∈ Finset.range (4 ^ k), ∑ u1' ∈ Finset.range (4 ^ k),
          if ∀ r : Fin (k + 1),
            tagR3LAt (db.val + 4 * qb') qc qd (u0d.val + 4 * u0') a r.val =
            tagR3LAt (db.val + 4 * qb') qc qd (u1d.val + 4 * u1') b r.val then 1 else 0
      · refine Finset.sum_congr rfl fun qb' _ => Finset.sum_comm
      exact Finset.sum_comm

/-- Modular base-4 digit invariance mod `16384 = 4^7`. -/
private theorem mod16384_digit (n : ℕ) (r : Fin 7) : ((n % 16384) / 4 ^ r.val) % 4 = (n / 4 ^ r.val) % 4 := by
  have hpow : 4 ^ r.val * 4 ∣ 16384 := by
    have hr := r.isLt; interval_cases r.val <;> decide
  obtain ⟨m, hm⟩ := hpow
  have hpos : 0 < 4 ^ r.val := Nat.pow_pos (by decide)
  have hdiv : n = (n / 16384) * (4 ^ r.val * 4 * m) + n % 16384 := by
    rw [← hm, mul_comm]; exact (Nat.div_add_mod n 16384).symm
  have hq : n / 4 ^ r.val = 4 * ((n / 16384) * m) + (n % 16384) / 4 ^ r.val := by
    have hrew : (n / 16384) * (4 ^ r.val * 4 * m) = 4 ^ r.val * (4 * ((n / 16384) * m)) := by ring
    conv_lhs => rw [hdiv, hrew]
    rw [Nat.mul_add_div hpos]
  rw [hq, Nat.mul_add_mod]

/-- Exact `Fin 16384` tag functions for Case 5 (`r = 2 + loop`) and `r = 3 + loop`. -/
private def tag5Fin (qb qc u : Fin 16384) (s : Fin 8) : Fin 7 × Bool → ZMod 2 :=
  fun p =>
    wordTag (u + qb + ⟨s.val % 2, by omega⟩) p.1 p.2 +
    wordTag (u + qc + ⟨(s.val / 2) % 2, by omega⟩) p.1 p.2 +
    wordTag (2 * u + ⟨(s.val / 4) % 2, by omega⟩) p.1 p.2

private def tagR3LFin (qb qc qd u : Fin 16384) (s : Fin 16) : Fin 7 × Bool → ZMod 2 :=
  fun p =>
    wordTag (u + qb + ⟨s.val % 2, by omega⟩) p.1 p.2 +
    wordTag (u + qc + ⟨(s.val / 2) % 2, by omega⟩) p.1 p.2 +
    wordTag (u + qd + ⟨(s.val / 4) % 2, by omega⟩) p.1 p.2 +
    wordTag (2 * u + ⟨(s.val / 8) % 2, by omega⟩) p.1 p.2

private theorem pack2_wordTag (x : Fin 16384) (r : Fin 7) :
    (pack2 (fun b => wordTag x r b)).val = digTagB ((x.val / 4 ^ r.val) % 4) :=
  pack2_digTag ⟨(x.val / 4 ^ r.val) % 4, Nat.mod_lt _ (by decide)⟩

private theorem pack2_tag5Fin (qb qc u : Fin 16384) (s : Fin 8) (r : Fin 7) :
    (pack2 (fun b => tag5Fin qb qc u s (r, b))).val = tag5At qb.val qc.val u.val s r.val := by
  have h1 : ∀ (a b c : Bool → ZMod 2), (pack2 (fun x => a x + b x + c x)).val =
      xor3 (xor3 (pack2 a).val (pack2 b).val) (pack2 c).val := by
    intro a b c
    change (pack2 ((a + b) + c)).val = _
    rw [pack2_add, pack2_add]
  unfold tag5Fin tag5At
  rw [h1]
  have h2 : ∀ x : Fin 16384, (pack2 (fun b => wordTag x (r, b).1 (r, b).2)).val =
      digTagB ((x.val / 4 ^ r.val) % 4) := fun x => pack2_wordTag x r
  rw [h2, h2, h2]
  have ha : ((u + qb + ⟨s.val % 2, by omega⟩ : Fin 16384).val / 4 ^ r.val) % 4 =
      ((u.val + qb.val + s.val % 2) / 4 ^ r.val) % 4 := by
    simp only [Fin.val_add, Nat.mod_add_mod]; exact mod16384_digit _ r
  have hb : ((u + qc + ⟨(s.val / 2) % 2, by omega⟩ : Fin 16384).val / 4 ^ r.val) % 4 =
      ((u.val + qc.val + (s.val / 2) % 2) / 4 ^ r.val) % 4 := by
    simp only [Fin.val_add, Nat.mod_add_mod]; exact mod16384_digit _ r
  have hc : ((2 * u + ⟨(s.val / 4) % 2, by omega⟩ : Fin 16384).val / 4 ^ r.val) % 4 =
      ((2 * u.val + (s.val / 4) % 2) / 4 ^ r.val) % 4 := by
    simp only [Fin.val_add, Fin.val_mul, show (2 : Fin 16384).val = 2 from rfl, Nat.mod_add_mod]
    exact mod16384_digit _ r
  rw [ha, hb, hc]

private theorem pack2_tagR3LFin (qb qc qd u : Fin 16384) (s : Fin 16) (r : Fin 7) :
    (pack2 (fun b => tagR3LFin qb qc qd u s (r, b))).val = tagR3LAt qb.val qc.val qd.val u.val s r.val := by
  have h1 : ∀ (a b c d : Bool → ZMod 2), (pack2 (fun x => a x + b x + c x + d x)).val =
      xor3 (xor3 (pack2 a).val (pack2 b).val) (xor3 (pack2 c).val (pack2 d).val) := by
    intro a b c d
    have hassoc : (fun x => a x + b x + c x + d x) = (a + b) + (c + d) := by
      funext x; simp only [Pi.add_apply]; ring
    rw [hassoc, pack2_add, pack2_add, pack2_add]
  unfold tagR3LFin tagR3LAt
  rw [h1]
  have h2 : ∀ x : Fin 16384, (pack2 (fun b => wordTag x (r, b).1 (r, b).2)).val =
      digTagB ((x.val / 4 ^ r.val) % 4) := fun x => pack2_wordTag x r
  rw [h2, h2, h2, h2]
  have ha : ((u + qb + ⟨s.val % 2, by omega⟩ : Fin 16384).val / 4 ^ r.val) % 4 =
      ((u.val + qb.val + s.val % 2) / 4 ^ r.val) % 4 := by
    simp only [Fin.val_add, Nat.mod_add_mod]; exact mod16384_digit _ r
  have hb : ((u + qc + ⟨(s.val / 2) % 2, by omega⟩ : Fin 16384).val / 4 ^ r.val) % 4 =
      ((u.val + qc.val + (s.val / 2) % 2) / 4 ^ r.val) % 4 := by
    simp only [Fin.val_add, Nat.mod_add_mod]; exact mod16384_digit _ r
  have hc : ((u + qd + ⟨(s.val / 4) % 2, by omega⟩ : Fin 16384).val / 4 ^ r.val) % 4 =
      ((u.val + qd.val + (s.val / 4) % 2) / 4 ^ r.val) % 4 := by
    simp only [Fin.val_add, Nat.mod_add_mod]; exact mod16384_digit _ r
  have hd : ((2 * u + ⟨(s.val / 8) % 2, by omega⟩ : Fin 16384).val / 4 ^ r.val) % 4 =
      ((2 * u.val + (s.val / 8) % 2) / 4 ^ r.val) % 4 := by
    simp only [Fin.val_add, Fin.val_mul, show (2 : Fin 16384).val = 2 from rfl, Nat.mod_add_mod]
    exact mod16384_digit _ r
  rw [ha, hb, hc, hd]

private def C5Fixed (qb qc : Fin 16384) (a b c d : Fin 8) : ℝ :=
  (∑ u0 : Fin 16384, ∑ u1 : Fin 16384, ∑ u2 : Fin 16384, ∑ u3 : Fin 16384,
    flag (tag5Fin qb qc u0 a + tag5Fin qb qc u1 b + tag5Fin qb qc u2 c + tag5Fin qb qc u3 d = 0)) /
    (16384 : ℝ) ^ 3

private theorem C5Fixed_nonneg (qb qc : Fin 16384) (a b c d : Fin 8) : 0 ≤ C5Fixed qb qc a b c d :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => flag_nonneg _) (by positivity)

private theorem fourier4_case5_eq (qb qc : Fin 16384) (w : Fin 8 → ℝ) :
    (∑ ξ : Fin 7 × Bool → ZMod 2,
      (∑ s : Fin 8, w s * (𝔼 u : Fin 16384, chi ξ (tag5Fin qb qc u s))) ^ 4) =
      ∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8, ∑ d : Fin 8,
        w a * w b * w c * w d * C5Fixed qb qc a b c d := by
  let f : (Fin 7 × Bool → ZMod 2) → ℝ := fun z0 =>
    ∑ s : Fin 8, w s * (𝔼 u : Fin 16384, flag (z0 = tag5Fin qb qc u s))
  have hhat : ∀ ξ : Fin 7 × Bool → ZMod 2,
      (∑ z0 : Fin 7 × Bool → ZMod 2, f z0 * chi ξ z0) =
        ∑ s : Fin 8, w s * (𝔼 u : Fin 16384, chi ξ (tag5Fin qb qc u s)) := by
    intro ξ
    simp only [f, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.expect_mul]
    rw [← Finset.expect_sum_comm]
    refine Finset.expect_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single (tag5Fin qb qc u s)]
    · rw [flag_true rfl, one_mul]
    · intro z0 _ hz0; rw [flag_false hz0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hfour := conv_eq_fourier 4 f 0
  have hcard : (Fintype.card (Fin 7 × Bool → ZMod 2) : ℝ) = 16384 := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; norm_num
  rw [hcard] at hfour
  simp only [chi_zero_right, mul_one, hhat] at hfour
  have hsum_eq :
      (∑ ξ : Fin 7 × Bool → ZMod 2, (∑ s : Fin 8, w s * (𝔼 u : Fin 16384, chi ξ (tag5Fin qb qc u s))) ^ 4) =
      16384 * ∑ z : Fin 4 → (Fin 7 × Bool → ZMod 2), flag ((∑ j : Fin 4, z j) = 0) * ∏ j : Fin 4, f (z j) := by
    rw [hfour]; ring
  rw [hsum_eq]
  have hprod : ∀ z : Fin 4 → (Fin 7 × Bool → ZMod 2),
      (∏ j : Fin 4, f (z j)) =
      ∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8, ∑ d : Fin 8,
        w a * w b * w c * w d *
        ((∑ u0 : Fin 16384, ∑ u1 : Fin 16384, ∑ u2 : Fin 16384, ∑ u3 : Fin 16384,
          flag (z 0 = tag5Fin qb qc u0 a) * flag (z 1 = tag5Fin qb qc u1 b) *
          flag (z 2 = tag5Fin qb qc u2 c) * flag (z 3 = tag5Fin qb qc u3 d)) / (16384 : ℝ) ^ 4) := by
    intro z
    rw [Fin.prod_univ_four]
    have hm : ∀ {ι : Type} [Fintype ι] (p q : ι → ℝ),
        (∑ a : ι, p a) * (∑ b : ι, q b) = ∑ a : ι, ∑ b : ι, p a * q b := fun p q => by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
    have h4 : ∀ {ι : Type} [Fintype ι] (g0 g1 g2 g3 : ι → ℝ),
        (∑ a : ι, g0 a) * (∑ b : ι, g1 b) * (∑ c : ι, g2 c) * (∑ d : ι, g3 d) =
        ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, g0 a * g1 b * g2 c * g3 d := by
      intro ι _ g0 g1 g2 g3
      rw [hm g0 g1, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      conv_lhs => arg 1; rw [Finset.mul_sum]
      exact hm (fun c => g0 a * g1 b * g2 c) g3
    dsimp only [f]
    rw [h4]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Nat.cast_ofNat]
    rw [show w a * ((∑ x : Fin 16384, flag (z 0 = tag5Fin qb qc x a)) / 16384) *
            (w b * ((∑ x : Fin 16384, flag (z 1 = tag5Fin qb qc x b)) / 16384)) *
            (w c * ((∑ x : Fin 16384, flag (z 2 = tag5Fin qb qc x c)) / 16384)) *
            (w d * ((∑ x : Fin 16384, flag (z 3 = tag5Fin qb qc x d)) / 16384)) =
            w a * w b * w c * w d *
              (((∑ x : Fin 16384, flag (z 0 = tag5Fin qb qc x a)) *
                (∑ x : Fin 16384, flag (z 1 = tag5Fin qb qc x b)) *
                (∑ x : Fin 16384, flag (z 2 = tag5Fin qb qc x c)) *
                (∑ x : Fin 16384, flag (z 3 = tag5Fin qb qc x d))) / (16384 : ℝ) ^ 4) by ring, h4]
  simp_rw [hprod, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
  have hcoll :
      (∑ z : Fin 4 → (Fin 7 × Bool → ZMod 2),
        flag ((∑ j : Fin 4, z j) = 0) *
        (w a * w b * w c * w d *
          ((∑ u0 : Fin 16384, ∑ u1 : Fin 16384, ∑ u2 : Fin 16384, ∑ u3 : Fin 16384,
            flag (z 0 = tag5Fin qb qc u0 a) * flag (z 1 = tag5Fin qb qc u1 b) *
            flag (z 2 = tag5Fin qb qc u2 c) * flag (z 3 = tag5Fin qb qc u3 d)) / (16384 : ℝ) ^ 4))) =
      w a * w b * w c * w d *
        ((∑ u0 : Fin 16384, ∑ u1 : Fin 16384, ∑ u2 : Fin 16384, ∑ u3 : Fin 16384,
          flag (tag5Fin qb qc u0 a + tag5Fin qb qc u1 b + tag5Fin qb qc u2 c + tag5Fin qb qc u3 d = 0)) /
          (16384 : ℝ) ^ 4) := by
    have hsw : ∀ z : Fin 4 → (Fin 7 × Bool → ZMod 2),
        flag ((∑ j : Fin 4, z j) = 0) *
        (w a * w b * w c * w d *
          ((∑ u0 : Fin 16384, ∑ u1 : Fin 16384, ∑ u2 : Fin 16384, ∑ u3 : Fin 16384,
            flag (z 0 = tag5Fin qb qc u0 a) * flag (z 1 = tag5Fin qb qc u1 b) *
            flag (z 2 = tag5Fin qb qc u2 c) * flag (z 3 = tag5Fin qb qc u3 d)) / (16384 : ℝ) ^ 4)) =
        (w a * w b * w c * w d / (16384 : ℝ) ^ 4) *
          ∑ u0 : Fin 16384, ∑ u1 : Fin 16384, ∑ u2 : Fin 16384, ∑ u3 : Fin 16384,
            flag ((∑ j : Fin 4, z j) = 0) *
            (flag (z 0 = tag5Fin qb qc u0 a) * flag (z 1 = tag5Fin qb qc u1 b) *
             flag (z 2 = tag5Fin qb qc u2 c) * flag (z 3 = tag5Fin qb qc u3 d)) := by
      intro z
      have hpush : ∀ (c : ℝ) (g : Fin 16384 → Fin 16384 → Fin 16384 → Fin 16384 → ℝ),
          c * ∑ u0, ∑ u1, ∑ u2, ∑ u3, g u0 u1 u2 u3 = ∑ u0, ∑ u1, ∑ u2, ∑ u3, c * g u0 u1 u2 u3 := fun c g => by
        simp only [Finset.mul_sum]
      rw [← hpush]; ring
    simp_rw [hsw]
    rw [← Finset.mul_sum, div_mul_eq_mul_div, mul_div_assoc]
    refine congrArg (fun t => w a * w b * w c * w d * (t / (16384 : ℝ) ^ 4)) ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u0 _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u1 _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u2 _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u3 _ => ?_
    let z0 : Fin 4 → (Fin 7 × Bool → ZMod 2) :=
      ![tag5Fin qb qc u0 a, tag5Fin qb qc u1 b, tag5Fin qb qc u2 c, tag5Fin qb qc u3 d]
    refine (Finset.sum_eq_single z0 ?_ ?_).trans ?_
    · intro z _ hz
      have hne : ∃ j : Fin 4, z j ≠ z0 j := by
        by_contra hall; push Not at hall; exact hz (funext hall)
      rcases hne with ⟨j, hj⟩
      fin_cases j
      · change z 0 ≠ tag5Fin qb qc u0 a at hj; rw [flag_false hj]; ring
      · change z 1 ≠ tag5Fin qb qc u1 b at hj; rw [flag_false hj]; ring
      · change z 2 ≠ tag5Fin qb qc u2 c at hj; rw [flag_false hj]; ring
      · change z 3 ≠ tag5Fin qb qc u3 d at hj; rw [flag_false hj]; ring
    · intro h; exact absurd (Finset.mem_univ z0) h
    · have hz0 : z0 0 = tag5Fin qb qc u0 a := rfl
      have hz1 : z0 1 = tag5Fin qb qc u1 b := rfl
      have hz2 : z0 2 = tag5Fin qb qc u2 c := rfl
      have hz3 : z0 3 = tag5Fin qb qc u3 d := rfl
      rw [Fin.sum_univ_four, hz0, hz1, hz2, hz3]
      rw [flag_true (rfl : tag5Fin qb qc u0 a = _), flag_true (rfl : tag5Fin qb qc u1 b = _),
          flag_true (rfl : tag5Fin qb qc u2 c = _), flag_true (rfl : tag5Fin qb qc u3 d = _),
          mul_one, mul_one, mul_one, mul_one]
  rw [← Finset.mul_sum, hcoll]
  unfold C5Fixed
  ring

private theorem expect_C5Fixed_le (qc : Fin 16384) (a b c d : Fin 8) :
    (𝔼 qb : Fin 16384, C5Fixed qb qc a b c d) ≤
      (getSym84 sym84_7 a.val b.val c.val d.val : ℝ) / (2 : ℝ) ^ 56 := by
  have hcount :
      (∑ qb : Fin 16384, ∑ u0 : Fin 16384, ∑ u1 : Fin 16384, ∑ u2 : Fin 16384, ∑ u3 : Fin 16384,
        flag (tag5Fin qb qc u0 a + tag5Fin qb qc u1 b + tag5Fin qb qc u2 c + tag5Fin qb qc u3 d = 0)) =
      (count5 7 qc.val a b c d : ℝ) := by
    rw [count5_eq_sum_range, show (4 : ℕ) ^ 7 = 16384 by decide]
    simp only [Nat.cast_sum]
    have hfin : ∀ (g : ℕ → ℝ), (∑ x ∈ Finset.range 16384, g x) = ∑ x : Fin 16384, g x.val := fun g =>
      (Fin.sum_univ_eq_sum_range g 16384).symm
    simp_rw [hfin]
    refine Finset.sum_congr rfl fun qb _ => Finset.sum_congr rfl fun u0 _ =>
      Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun u2 _ => Finset.sum_congr rfl fun u3 _ => ?_
    have hiff :
        (tag5Fin qb qc u0 a + tag5Fin qb qc u1 b + tag5Fin qb qc u2 c + tag5Fin qb qc u3 d = 0) ↔
        (∀ r : Fin 7,
          xor3 (xor3 (tag5At qb.val qc.val u0.val a r.val) (tag5At qb.val qc.val u1.val b r.val))
               (tag5At qb.val qc.val u2.val c r.val) = tag5At qb.val qc.val u3.val d r.val) := by
      have hchar2 : ∀ x y : Fin 7 × Bool → ZMod 2, x + y = 0 ↔ x = y := fun x y => by
        constructor
        · intro h; funext p; have hp := congrFun h p
          simp only [Pi.add_apply, Pi.zero_apply] at hp
          have := ZMod.val_lt (x p); have := ZMod.val_lt (y p)
          have h01 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := fun t => by
            have := ZMod.val_lt t; interval_cases hv : t.val
            · left; exact (ZMod.val_eq_zero _).mp hv
            · right; rw [← ZMod.natCast_zmod_val t, hv]; rfl
          rcases h01 (x p) with hx | hx <;> rcases h01 (y p) with hy | hy <;>
            simp [hx, hy] at hp ⊢
        · intro h; subst h; funext p; simp only [Pi.add_apply, Pi.zero_apply]
          have h01 : ∀ t : ZMod 2, t + t = 0 := by decide
          exact h01 (x p)
      rw [hchar2]
      constructor
      · intro h r
        have hr : (fun b0 => tag5Fin qb qc u0 a (r, b0) + tag5Fin qb qc u1 b (r, b0) + tag5Fin qb qc u2 c (r, b0)) =
            (fun b0 => tag5Fin qb qc u3 d (r, b0)) := funext fun b0 => congrFun h (r, b0)
        have hp := (pack2_eq_iff _ _).mp hr
        have hadd : (pack2 (fun b0 => tag5Fin qb qc u0 a (r, b0) + tag5Fin qb qc u1 b (r, b0) + tag5Fin qb qc u2 c (r, b0))).val =
            xor3 (xor3 (pack2 (fun b0 => tag5Fin qb qc u0 a (r, b0))).val
                       (pack2 (fun b0 => tag5Fin qb qc u1 b (r, b0))).val)
                 (pack2 (fun b0 => tag5Fin qb qc u2 c (r, b0))).val := by
          change (pack2 (((fun b0 => tag5Fin qb qc u0 a (r, b0)) + (fun b0 => tag5Fin qb qc u1 b (r, b0))) +
            (fun b0 => tag5Fin qb qc u2 c (r, b0)))).val = _
          rw [pack2_add, pack2_add]
        rw [hadd, pack2_tag5Fin, pack2_tag5Fin, pack2_tag5Fin, pack2_tag5Fin] at hp
        exact hp
      · intro hall
        funext ⟨r, b0⟩
        have hr := hall r
        rw [← pack2_tag5Fin, ← pack2_tag5Fin, ← pack2_tag5Fin, ← pack2_tag5Fin] at hr
        have hadd : xor3 (xor3 (pack2 (fun b' => tag5Fin qb qc u0 a (r, b'))).val
                               (pack2 (fun b' => tag5Fin qb qc u1 b (r, b'))).val)
                         (pack2 (fun b' => tag5Fin qb qc u2 c (r, b'))).val =
            (pack2 (fun b' => tag5Fin qb qc u0 a (r, b') + tag5Fin qb qc u1 b (r, b') + tag5Fin qb qc u2 c (r, b'))).val := by
          change _ = (pack2 (((fun b' => tag5Fin qb qc u0 a (r, b')) + (fun b' => tag5Fin qb qc u1 b (r, b'))) +
            (fun b' => tag5Fin qb qc u2 c (r, b')))).val
          rw [pack2_add, pack2_add]
        rw [hadd] at hr
        exact congrFun ((pack2_eq_iff _ _).mpr hr) b0
    by_cases h : tag5Fin qb qc u0 a + tag5Fin qb qc u1 b + tag5Fin qb qc u2 c + tag5Fin qb qc u3 d = 0
    · rw [flag_true h]
      split_ifs with hc
      · simp
      · exact absurd (hiff.mp h) hc
    · rw [flag_false h]
      split_ifs with hc
      · exact absurd (hiff.mpr hc) h
      · simp
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Nat.cast_ofNat]
  unfold C5Fixed
  rw [← Finset.sum_div, div_div, hcount, show (16384 : ℝ) ^ 3 * 16384 = (2 : ℝ) ^ 56 by norm_num]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hle := count5_le_sym84 7 le_rfl qc.val a b c d
  exact_mod_cast hle

private def CR3LFixed (qb qc qd : Fin 16384) (a b : Fin 16) : ℝ :=
  (∑ u0 : Fin 16384, ∑ u1 : Fin 16384,
    flag (tagR3LFin qb qc qd u0 a + tagR3LFin qb qc qd u1 b = 0)) / (16384 : ℝ)

private theorem CR3LFixed_nonneg (qb qc qd : Fin 16384) (a b : Fin 16) : 0 ≤ CR3LFixed qb qc qd a b :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => flag_nonneg _) (by positivity)

private theorem fourier2_r3l_eq (qb qc qd : Fin 16384) (w : Fin 16 → ℝ) :
    (∑ ξ : Fin 7 × Bool → ZMod 2,
      (∑ s : Fin 16, w s * (𝔼 u : Fin 16384, chi ξ (tagR3LFin qb qc qd u s))) ^ 2) =
      ∑ a : Fin 16, ∑ b : Fin 16, w a * w b * CR3LFixed qb qc qd a b := by
  let f : (Fin 7 × Bool → ZMod 2) → ℝ := fun z0 =>
    ∑ s : Fin 16, w s * (𝔼 u : Fin 16384, flag (z0 = tagR3LFin qb qc qd u s))
  have hhat : ∀ ξ : Fin 7 × Bool → ZMod 2,
      (∑ z0 : Fin 7 × Bool → ZMod 2, f z0 * chi ξ z0) =
        ∑ s : Fin 16, w s * (𝔼 u : Fin 16384, chi ξ (tagR3LFin qb qc qd u s)) := by
    intro ξ
    simp only [f, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.expect_mul]
    rw [← Finset.expect_sum_comm]
    refine Finset.expect_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single (tagR3LFin qb qc qd u s)]
    · rw [flag_true rfl, one_mul]
    · intro z0 _ hz0; rw [flag_false hz0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hfour := conv_eq_fourier 2 f 0
  have hcard : (Fintype.card (Fin 7 × Bool → ZMod 2) : ℝ) = 16384 := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; norm_num
  rw [hcard] at hfour
  simp only [chi_zero_right, mul_one, hhat] at hfour
  have hsum_eq :
      (∑ ξ : Fin 7 × Bool → ZMod 2, (∑ s : Fin 16, w s * (𝔼 u : Fin 16384, chi ξ (tagR3LFin qb qc qd u s))) ^ 2) =
      16384 * ∑ z : Fin 2 → (Fin 7 × Bool → ZMod 2), flag ((∑ j : Fin 2, z j) = 0) * ∏ j : Fin 2, f (z j) := by
    rw [hfour]; ring
  rw [hsum_eq]
  have hprod : ∀ z : Fin 2 → (Fin 7 × Bool → ZMod 2),
      (∏ j : Fin 2, f (z j)) =
      ∑ a : Fin 16, ∑ b : Fin 16,
        w a * w b *
        ((∑ u0 : Fin 16384, ∑ u1 : Fin 16384,
          flag (z 0 = tagR3LFin qb qc qd u0 a) * flag (z 1 = tagR3LFin qb qc qd u1 b)) / (16384 : ℝ) ^ 2) := by
    intro z
    rw [Fin.prod_univ_two]
    have h2 : ∀ {ι : Type} [Fintype ι] (g0 g1 : ι → ℝ),
        (∑ a : ι, g0 a) * (∑ b : ι, g1 b) = ∑ a : ι, ∑ b : ι, g0 a * g1 b := fun g0 g1 => by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
    dsimp only [f]
    rw [h2]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Nat.cast_ofNat]
    rw [show w a * ((∑ x : Fin 16384, flag (z 0 = tagR3LFin qb qc qd x a)) / 16384) *
            (w b * ((∑ x : Fin 16384, flag (z 1 = tagR3LFin qb qc qd x b)) / 16384)) =
            w a * w b * (((∑ x : Fin 16384, flag (z 0 = tagR3LFin qb qc qd x a)) *
                          (∑ x : Fin 16384, flag (z 1 = tagR3LFin qb qc qd x b))) / (16384 : ℝ) ^ 2) by ring, h2]
  simp_rw [hprod, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
  have hcoll :
      (∑ z : Fin 2 → (Fin 7 × Bool → ZMod 2),
        flag ((∑ j : Fin 2, z j) = 0) *
        (w a * w b *
          ((∑ u0 : Fin 16384, ∑ u1 : Fin 16384,
            flag (z 0 = tagR3LFin qb qc qd u0 a) * flag (z 1 = tagR3LFin qb qc qd u1 b)) / (16384 : ℝ) ^ 2))) =
      w a * w b *
        ((∑ u0 : Fin 16384, ∑ u1 : Fin 16384,
          flag (tagR3LFin qb qc qd u0 a + tagR3LFin qb qc qd u1 b = 0)) / (16384 : ℝ) ^ 2) := by
    have hsw : ∀ z : Fin 2 → (Fin 7 × Bool → ZMod 2),
        flag ((∑ j : Fin 2, z j) = 0) *
        (w a * w b *
          ((∑ u0 : Fin 16384, ∑ u1 : Fin 16384,
            flag (z 0 = tagR3LFin qb qc qd u0 a) * flag (z 1 = tagR3LFin qb qc qd u1 b)) / (16384 : ℝ) ^ 2)) =
        (w a * w b / (16384 : ℝ) ^ 2) *
          ∑ u0 : Fin 16384, ∑ u1 : Fin 16384,
            flag ((∑ j : Fin 2, z j) = 0) *
            (flag (z 0 = tagR3LFin qb qc qd u0 a) * flag (z 1 = tagR3LFin qb qc qd u1 b)) := by
      intro z
      have hpush : ∀ (c : ℝ) (g : Fin 16384 → Fin 16384 → ℝ),
          c * ∑ u0, ∑ u1, g u0 u1 = ∑ u0, ∑ u1, c * g u0 u1 := fun c g => by
        simp only [Finset.mul_sum]
      rw [← hpush]; ring
    simp_rw [hsw]
    rw [← Finset.mul_sum, div_mul_eq_mul_div, mul_div_assoc]
    refine congrArg (fun t => w a * w b * (t / (16384 : ℝ) ^ 2)) ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u0 _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u1 _ => ?_
    let z0 : Fin 2 → (Fin 7 × Bool → ZMod 2) := ![tagR3LFin qb qc qd u0 a, tagR3LFin qb qc qd u1 b]
    refine (Finset.sum_eq_single z0 ?_ ?_).trans ?_
    · intro z _ hz
      have hne : ∃ j : Fin 2, z j ≠ z0 j := by
        by_contra hall; push Not at hall; exact hz (funext hall)
      rcases hne with ⟨j, hj⟩
      fin_cases j
      · change z 0 ≠ tagR3LFin qb qc qd u0 a at hj; rw [flag_false hj]; ring
      · change z 1 ≠ tagR3LFin qb qc qd u1 b at hj; rw [flag_false hj]; ring
    · intro h; exact absurd (Finset.mem_univ z0) h
    · have hz0 : z0 0 = tagR3LFin qb qc qd u0 a := rfl
      have hz1 : z0 1 = tagR3LFin qb qc qd u1 b := rfl
      rw [Fin.sum_univ_two, hz0, hz1]
      rw [flag_true (rfl : tagR3LFin qb qc qd u0 a = _), flag_true (rfl : tagR3LFin qb qc qd u1 b = _),
          mul_one, mul_one]
  rw [← Finset.mul_sum, hcoll]
  unfold CR3LFixed
  ring

private theorem expect_CR3LFixed_le (qc qd : Fin 16384) (a b : Fin 16) :
    (𝔼 qb : Fin 16384, CR3LFixed qb qc qd a b) ≤ (2056254720 : ℝ) / (16 : ℝ) ^ 7 := by
  have hcount :
      (∑ qb : Fin 16384, ∑ u0 : Fin 16384, ∑ u1 : Fin 16384,
        flag (tagR3LFin qb qc qd u0 a + tagR3LFin qb qc qd u1 b = 0)) =
      (countR3L 7 qc.val qd.val a b : ℝ) := by
    rw [countR3L_eq_sum_range, show (4 : ℕ) ^ 7 = 16384 by decide]
    simp only [Nat.cast_sum]
    have hfin : ∀ (g : ℕ → ℝ), (∑ x ∈ Finset.range 16384, g x) = ∑ x : Fin 16384, g x.val := fun g =>
      (Fin.sum_univ_eq_sum_range g 16384).symm
    simp_rw [hfin]
    refine Finset.sum_congr rfl fun qb _ => Finset.sum_congr rfl fun u0 _ => Finset.sum_congr rfl fun u1 _ => ?_
    have hiff :
        (tagR3LFin qb qc qd u0 a + tagR3LFin qb qc qd u1 b = 0) ↔
        (∀ r : Fin 7, tagR3LAt qb.val qc.val qd.val u0.val a r.val = tagR3LAt qb.val qc.val qd.val u1.val b r.val) := by
      have hchar2 : ∀ x y : Fin 7 × Bool → ZMod 2, x + y = 0 ↔ x = y := fun x y => by
        constructor
        · intro h; funext p; have hp := congrFun h p
          simp only [Pi.add_apply, Pi.zero_apply] at hp
          have h01 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := fun t => by
            have := ZMod.val_lt t; interval_cases hv : t.val
            · left; exact (ZMod.val_eq_zero _).mp hv
            · right; rw [← ZMod.natCast_zmod_val t, hv]; rfl
          rcases h01 (x p) with hx | hx <;> rcases h01 (y p) with hy | hy <;> simp [hx, hy] at hp ⊢
        · intro h; subst h; funext p; simp only [Pi.add_apply, Pi.zero_apply]
          have h01 : ∀ t : ZMod 2, t + t = 0 := by decide
          exact h01 (x p)
      rw [hchar2]
      constructor
      · intro h r
        have hr : (fun b0 => tagR3LFin qb qc qd u0 a (r, b0)) = (fun b0 => tagR3LFin qb qc qd u1 b (r, b0)) :=
          funext fun b0 => congrFun h (r, b0)
        have hp := (pack2_eq_iff _ _).mp hr
        rw [pack2_tagR3LFin, pack2_tagR3LFin] at hp
        exact hp
      · intro hall
        funext ⟨r, b0⟩
        have hr := hall r
        rw [← pack2_tagR3LFin, ← pack2_tagR3LFin] at hr
        exact congrFun ((pack2_eq_iff _ _).mpr hr) b0
    by_cases h : tagR3LFin qb qc qd u0 a + tagR3LFin qb qc qd u1 b = 0
    · rw [flag_true h]
      split_ifs with hc
      · simp
      · exact absurd (hiff.mp h) hc
    · rw [flag_false h]
      split_ifs with hc
      · exact absurd (hiff.mpr hc) h
      · simp
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Nat.cast_ofNat]
  unfold CR3LFixed
  rw [← Finset.sum_div, div_div, hcount, show (16384 : ℝ) * 16384 = (16 : ℝ) ^ 7 by norm_num]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have htop : getSym162 sym162_7 a.val b.val ≤ 2056254720 := by
    have h := ok_r3l_top
    simp only [List.all_eq_true, List.mem_range, Nat.ble_eq] at h
    exact h a.val a.isLt b.val b.isLt
  have hle := (countR3L_le_sym162 7 le_rfl qc.val qd.val a b).trans htop
  exact_mod_cast hle

/-! ## Section 4: `branch_case5` (`r = 2 + loop`) and `branch_r3_loop` (`r = 3 + loop`) -/

private theorem qWord_add_small_eq' (x : ℤ) {δ : ℕ} (hδ : δ < 262144) :
    qWord (x + δ) = qWord x + (if 262144 - (rWord x).val ≤ δ then 1 else 0) := by
  have hdx := word_decomp x
  have hmod : (x + δ + 262144 * 10922 + 131072) % (2 ^ 32 : ℤ) =
      (262144 * ((qWord x).val : ℤ) + ((rWord x).val : ℤ) + (δ : ℤ)) % (2 ^ 32 : ℤ) := by
    have h1 : x + δ + 262144 * 10922 + 131072 = (x + 262144 * 10922 + 131072) + δ := by ring
    rw [h1, Int.add_emod, hdx, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ δ) (by omega : (δ : ℤ) < 2 ^ 32)]
  set q := (qWord x).val
  set r := (rWord x).val
  have hq : q < 16384 := (qWord x).isLt
  have hr : r < 262144 := (rWord x).isLt
  by_cases hlt : 262144 - r ≤ δ
  · simp only [hlt, ↓reduceIte]
    apply Fin.ext; unfold qWord; simp only [Fin.val_add, Fin.val_one]; rw [hmod]
    by_cases hqtop : q + 1 < 16384
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    · have : (262144 * (q : ℤ) + r + δ) % (2 ^ 32 : ℤ) = (r + δ - 262144 : ℤ) := by
        have h2 : 262144 * (q : ℤ) + r + δ = (r + δ - 262144 : ℤ) + 2 ^ 32 := by omega
        rw [h2, Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [this]; omega
  · simp only [hlt, ↓reduceIte, add_zero]
    apply Fin.ext; unfold qWord; dsimp only; rw [hmod]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega

private theorem qr_of_linear' {x : ℤ} {Q R : ℕ}
    (hsum : (x + 262144 * 10922 + 131072) % (2 ^ 32 : ℤ) = (262144 * (Q : ℤ) + (R : ℤ)) % (2 ^ 32 : ℤ)) :
    (qWord x).val = (Q + R / 262144) % 16384 ∧ (rWord x).val = R % 262144 := by
  set Q' := Q + R / 262144
  set R' := R % 262144
  have hQR : 262144 * (Q : ℤ) + (R : ℤ) = 262144 * (Q' : ℤ) + (R' : ℤ) := by
    have : 262144 * (R / 262144) + R % 262144 = R := Nat.div_add_mod R 262144
    omega
  have hR' : R' < 262144 := Nat.mod_lt R (by decide)
  have hmod : (262144 * (Q' : ℤ) + (R' : ℤ)) % (2 ^ 32 : ℤ) =
      262144 * ((Q' % 16384 : ℕ) : ℤ) + (R' : ℤ) := by
    have hdiv : Q' = 16384 * (Q' / 16384) + Q' % 16384 := (Nat.div_add_mod Q' 16384).symm
    have heq : 262144 * (Q' : ℤ) + (R' : ℤ) =
        (262144 * ((Q' % 16384 : ℕ) : ℤ) + (R' : ℤ)) + ((Q' / 16384 : ℕ) : ℤ) * (2 ^ 32 : ℤ) := by
      have : (Q' : ℤ) = 16384 * ((Q' / 16384 : ℕ) : ℤ) + ((Q' % 16384 : ℕ) : ℤ) := by exact_mod_cast hdiv
      rw [this]; ring
    rw [heq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) (by
      have := Nat.mod_lt Q' (by decide : 0 < 16384); omega)]
  have htot : (x + 262144 * 10922 + 131072) % (2 ^ 32 : ℤ) =
      262144 * ((Q' % 16384 : ℕ) : ℤ) + (R' : ℤ) := hsum.trans (by rw [hQR, hmod])
  constructor
  · unfold qWord; dsimp only; rw [htot]
    have hdiv : (262144 * ((Q' % 16384 : ℕ) : ℤ) + (R' : ℤ)) / 262144 = ((Q' % 16384 : ℕ) : ℤ) := by
      rw [Int.mul_add_ediv_left _ _ (by decide), Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
    rw [hdiv]; exact Int.toNat_natCast _
  · unfold rWord; dsimp only; rw [htot]
    have hrem : (262144 * ((Q' % 16384 : ℕ) : ℤ) + (R' : ℤ)) % 262144 = (R' : ℤ) := by
      rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hrem]; exact Int.toNat_natCast _

/-- Cleaned Case 5 box weight table (using tie-breaking `rB ≠ 0, 131072` and `rC ≠ 0, 131072`). -/
def intervalW1024Clean (b0 b1 c0 c1 : ℕ) : O8 ℕ :=
  let ev0 (i1 i2 i3 : ℕ) : ℕ :=
    let L := maxB (512 * i3) (maxB ((1024 - b1) * i1) ((1024 - c1) * i2))
    let R := minB (512 * (i3 + 1)) (minB (cond (Nat.beq i1 1) 1024 (1024 - b0)) (cond (Nat.beq i2 1) 1024 (1024 - c0)))
    R - L
  let cell (s i1 i2 i3 : ℕ) : ℕ :=
    ev0 i1 i2 i3 +
    (cond (Nat.beq s 0) 87 0) +
    (cond (Nat.beq i3 1)
      (let ok1 := (Nat.beq i1 0 && Nat.ble (b0 + 1) 512) || (Nat.beq i1 1 && Nat.ble 513 b1)
       let ok2 := (Nat.beq i2 0 && Nat.ble (c0 + 1) 512) || (Nat.beq i2 1 && Nat.ble 513 c1)
       cond (ok1 && ok2) 87 0) 0) +
    (cond (Nat.beq i1 1)
      (let ok2 := (Nat.beq i2 0 && Nat.ble (c0 + 1) b1) || (Nat.beq i2 1 && Nat.ble (b0 + 1) c1)
       let ok3 := (Nat.beq i3 0 && Nat.ble 513 b1) || (Nat.beq i3 1 && Nat.ble (b0 + 1) 512)
       cond (ok2 && ok3) 87 0) 0) +
    (cond (Nat.beq i2 1)
      (let ok1 := (Nat.beq i1 0 && Nat.ble (b0 + 1) c1) || (Nat.beq i1 1 && Nat.ble (c0 + 1) b1)
       let ok3 := (Nat.beq i3 0 && Nat.ble 513 c1) || (Nat.beq i3 1 && Nat.ble (c0 + 1) 512)
       cond (ok1 && ok3) 87 0) 0)
  O8.mk (cell 0 0 0 0) (cell 1 1 0 0) (cell 2 0 1 0) (cell 3 1 1 0)
        (cell 4 0 0 1) (cell 5 1 0 1) (cell 6 0 1 1) (cell 7 1 1 1)

def evalBoxClean (st_mv : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (b0 b1 c0 c1 : ℕ) : ℕ :=
  match intervalW1024Clean b0 b1 c0 c1 with
  | O8.mk w0 w1 w2 w3 w4 w5 w6 w7 => sumWPoly4 st_mv w0 w1 w2 w3 w4 w5 w6 w7 0

def rGrid32Cols : List (List ℕ) := [
  [159, 141, 141, 141, 141, 141, 141, 141, 141, 142, 143, 143, 144, 160, 160, 160, 145, 144, 143, 143, 142, 142, 142, 142, 142, 142, 142, 142, 142, 173, 174, 174],
  [158, 158, 141, 141, 141, 141, 141, 141, 141, 141, 142, 142, 143, 159, 159, 159, 144, 143, 143, 142, 142, 141, 141, 141, 141, 141, 142, 142, 142, 163, 173, 174],
  [158, 158, 158, 141, 140, 140, 140, 140, 140, 141, 141, 142, 142, 158, 158, 158, 143, 143, 142, 142, 141, 141, 141, 141, 141, 141, 141, 142, 142, 162, 162, 173],
  [157, 158, 158, 158, 140, 140, 140, 140, 140, 140, 141, 141, 142, 157, 157, 157, 143, 142, 141, 141, 141, 141, 141, 141, 141, 141, 141, 141, 142, 162, 162, 162],
  [140, 157, 158, 158, 158, 140, 140, 140, 140, 140, 140, 140, 141, 156, 157, 157, 142, 142, 141, 141, 141, 141, 141, 141, 141, 141, 141, 141, 141, 162, 161, 161],
  [140, 140, 157, 158, 158, 158, 140, 140, 140, 140, 140, 140, 140, 156, 156, 156, 142, 141, 141, 141, 140, 140, 140, 140, 141, 141, 141, 141, 141, 162, 161, 161],
  [140, 140, 140, 157, 157, 157, 157, 140, 140, 140, 140, 140, 140, 156, 156, 156, 141, 141, 141, 140, 140, 140, 140, 140, 140, 141, 141, 141, 141, 162, 161, 161],
  [140, 140, 140, 140, 157, 157, 157, 157, 140, 140, 140, 140, 140, 155, 156, 156, 141, 141, 140, 140, 140, 140, 140, 140, 140, 140, 141, 141, 141, 162, 161, 161],
  [140, 140, 140, 140, 140, 157, 157, 157, 157, 140, 140, 140, 140, 155, 155, 156, 141, 141, 140, 140, 140, 140, 140, 140, 140, 140, 141, 141, 141, 162, 161, 161],
  [140, 140, 140, 140, 139, 139, 157, 157, 157, 157, 140, 140, 140, 155, 155, 156, 141, 141, 140, 140, 140, 140, 140, 140, 140, 140, 141, 141, 141, 162, 162, 162],
  [141, 140, 140, 140, 140, 139, 139, 157, 158, 158, 158, 140, 140, 155, 155, 155, 141, 141, 140, 140, 140, 140, 140, 140, 140, 141, 141, 141, 142, 163, 162, 162],
  [141, 140, 140, 140, 140, 140, 140, 140, 157, 158, 158, 158, 140, 155, 155, 155, 141, 141, 141, 140, 140, 140, 140, 140, 140, 141, 141, 141, 142, 163, 163, 163],
  [142, 141, 140, 140, 140, 140, 140, 140, 140, 157, 158, 158, 158, 155, 155, 156, 141, 141, 141, 140, 140, 140, 140, 140, 141, 141, 141, 142, 142, 164, 164, 164],
  [142, 142, 141, 140, 140, 140, 140, 140, 140, 140, 157, 158, 158, 180, 155, 156, 141, 141, 141, 141, 141, 141, 141, 141, 141, 141, 142, 142, 143, 165, 165, 165],
  [143, 142, 142, 141, 141, 140, 140, 140, 140, 140, 140, 158, 158, 180, 180, 156, 141, 141, 141, 141, 141, 141, 141, 141, 141, 142, 142, 143, 144, 167, 166, 166],
  [145, 143, 142, 142, 141, 141, 140, 140, 140, 140, 140, 140, 158, 181, 181, 181, 142, 141, 141, 141, 141, 141, 141, 141, 142, 142, 143, 144, 145, 168, 168, 168],
  [145, 144, 143, 142, 141, 141, 141, 141, 141, 141, 141, 141, 141, 180, 180, 180, 157, 140, 140, 140, 140, 140, 140, 141, 141, 142, 142, 143, 144, 168, 168, 168],
  [144, 143, 142, 141, 141, 140, 140, 140, 140, 140, 140, 140, 140, 155, 179, 180, 157, 157, 140, 140, 140, 140, 140, 140, 140, 141, 141, 142, 143, 166, 166, 166],
  [142, 142, 141, 141, 140, 140, 140, 140, 140, 140, 140, 140, 140, 155, 155, 179, 157, 157, 157, 139, 139, 139, 139, 140, 140, 140, 141, 141, 142, 165, 164, 164],
  [142, 141, 140, 140, 140, 140, 139, 139, 139, 139, 140, 140, 140, 155, 155, 155, 156, 157, 157, 157, 139, 139, 139, 139, 139, 140, 140, 141, 141, 163, 163, 163],
  [141, 140, 140, 140, 139, 139, 139, 139, 139, 139, 139, 140, 140, 155, 155, 155, 139, 156, 156, 156, 156, 139, 139, 139, 139, 139, 140, 140, 141, 162, 162, 162],
  [141, 140, 140, 139, 139, 139, 139, 139, 139, 139, 139, 139, 140, 155, 155, 155, 139, 139, 156, 156, 156, 156, 139, 139, 139, 139, 139, 140, 140, 161, 161, 161],
  [140, 140, 140, 139, 139, 139, 139, 139, 139, 139, 139, 139, 140, 155, 155, 155, 139, 139, 139, 156, 156, 156, 156, 139, 139, 139, 139, 139, 140, 161, 161, 161],
  [140, 140, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 140, 155, 155, 155, 139, 139, 139, 139, 156, 156, 156, 156, 139, 139, 139, 139, 139, 160, 160, 160],
  [140, 140, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 140, 155, 155, 155, 139, 139, 139, 139, 139, 156, 157, 157, 157, 139, 139, 139, 139, 160, 160, 160],
  [140, 140, 140, 139, 139, 139, 139, 139, 139, 139, 139, 140, 140, 155, 155, 155, 140, 139, 139, 139, 139, 139, 156, 157, 157, 157, 139, 139, 139, 160, 160, 160],
  [140, 140, 140, 140, 139, 139, 139, 139, 139, 139, 140, 140, 140, 156, 156, 156, 140, 140, 139, 139, 139, 139, 139, 156, 157, 157, 157, 139, 139, 160, 160, 160],
  [140, 140, 140, 140, 140, 140, 139, 140, 140, 140, 140, 140, 141, 156, 156, 156, 141, 140, 140, 140, 139, 139, 139, 139, 157, 157, 157, 157, 139, 160, 160, 160],
  [141, 140, 140, 140, 140, 140, 140, 140, 140, 140, 140, 141, 142, 157, 157, 157, 142, 141, 140, 140, 140, 140, 139, 139, 139, 157, 158, 157, 157, 160, 160, 161],
  [141, 141, 141, 140, 140, 140, 140, 140, 140, 141, 141, 142, 142, 158, 158, 158, 142, 142, 141, 141, 140, 140, 140, 140, 140, 140, 157, 158, 158, 173, 161, 161],
  [141, 141, 141, 141, 141, 141, 141, 141, 141, 141, 142, 143, 143, 158, 158, 158, 144, 143, 142, 141, 141, 141, 140, 140, 140, 140, 140, 158, 158, 174, 173, 161],
  [142, 142, 141, 141, 141, 141, 141, 141, 142, 142, 143, 144, 145, 159, 159, 159, 145, 144, 143, 142, 142, 141, 141, 141, 141, 141, 141, 141, 158, 174, 174, 173]
]

def checkCol32 (st_mv : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (pow72 ic : ℕ) (col : List ℕ) : Bool :=
  let cLo := ic * 32
  let cHi := cLo + 32
  let rec loop (ib : ℕ) (rem : List ℕ) (sumR : ℕ) : Bool :=
    match rem with
    | [] => Nat.beq ib 32 && Nat.ble sumR 4812
    | r :: tl =>
      let yLo := ib * 32; let yHi := yLo + 32
      let val := cond (Nat.ble (yHi + 87) 1024)
        (evalBoxClean st_mv yLo (yHi + 87) cLo cHi)
        (evalBoxClean st_mv yLo 1024 cLo cHi + evalBoxClean st_mv 0 (yHi + 87 - 1024) cLo cHi)
      Nat.ble val (r * r * r * r * pow72) && loop (ib + 1) tl (sumR + r)
  loop 0 col 0

def checkAllCols32 (st_mv : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (pow72 : ℕ) (cols : List (List ℕ)) : Bool :=
  let rec go (ic : ℕ) : List (List ℕ) → Bool
    | [] => Nat.beq ic 32
    | col :: tl => checkCol32 st_mv pow72 ic col && go (ic + 1) tl
  go 0 cols

set_option maxRecDepth 100000 in
theorem ok_grid_cols : checkAllCols32 litStMv6 litPow72 rGrid32Cols = true := by decide +kernel

private theorem litPow72_eq : litPow72 = 2 ^ 72 := by decide

private def sort4Fin8 (a b c d : Fin 8) : Fin 8 × Fin 8 × Fin 8 × Fin 8 :=
  let (a, b) := if a.val ≤ b.val then (a, b) else (b, a)
  let (c, d) := if c.val ≤ d.val then (c, d) else (d, c)
  let (a, c) := if a.val ≤ c.val then (a, c) else (c, a)
  let (b, d) := if b.val ≤ d.val then (b, d) else (d, b)
  let (b, c) := if b.val ≤ c.val then (b, c) else (c, b)
  (a, b, c, d)

private def orbit24List (a b c d : Fin 8) : List (Fin 8 × Fin 8 × Fin 8 × Fin 8) :=
  [(a,b,c,d), (a,b,d,c), (a,c,b,d), (a,c,d,b), (a,d,b,c), (a,d,c,b),
   (b,a,c,d), (b,a,d,c), (b,c,a,d), (b,c,d,a), (b,d,a,c), (b,d,c,a),
   (c,a,b,d), (c,a,d,b), (c,b,a,d), (c,b,d,a), (c,d,a,b), (c,d,b,a),
   (d,a,b,c), (d,a,c,b), (d,b,a,c), (d,b,c,a), (d,c,a,b), (d,c,b,a)]

private def orbit24Fin4 (a b c d : Fin 4) : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(a,b,c,d), (a,b,d,c), (a,c,b,d), (a,c,d,b), (a,d,b,c), (a,d,c,b),
   (b,a,c,d), (b,a,d,c), (b,c,a,d), (b,c,d,a), (b,d,a,c), (b,d,c,a),
   (c,a,b,d), (c,a,d,b), (c,b,a,d), (c,b,d,a), (c,d,a,b), (c,d,b,a),
   (d,a,b,c), (d,a,c,b), (d,b,a,c), (d,b,c,a), (d,c,a,b), (d,c,b,a)]

private theorem orbit24_card_0000 : (orbit24Fin4 0 0 0 0).toFinset.card = 1 := by decide
private theorem orbit24_card_0003 : (orbit24Fin4 0 0 0 3).toFinset.card = 4 := by decide
private theorem orbit24_card_0111 : (orbit24Fin4 0 1 1 1).toFinset.card = 4 := by decide
private theorem orbit24_card_0022 : (orbit24Fin4 0 0 2 2).toFinset.card = 6 := by decide
private theorem orbit24_card_0023 : (orbit24Fin4 0 0 2 3).toFinset.card = 12 := by decide
private theorem orbit24_card_0113 : (orbit24Fin4 0 1 1 3).toFinset.card = 12 := by decide
private theorem orbit24_card_0122 : (orbit24Fin4 0 1 2 2).toFinset.card = 12 := by decide
private theorem orbit24_card_0123 : (orbit24Fin4 0 1 2 3).toFinset.card = 24 := by decide

private def gw8 (w : Fin 8 → ℕ) : ℕ → ℕ
  | 0 => w 0 | 1 => w 1 | 2 => w 2 | 3 => w 3 | 4 => w 4 | 5 => w 5 | 6 => w 6 | _ => w 7

set_option maxHeartbeats 800000 in
/-- Orbit-size identity on `Fin 8^4` for any `S_4`-symmetric odd-parity-vanishing tensor `t`. -/
private theorem sumWPoly4_eq_fin8 (w : Fin 8 → ℕ) :
    sumWPoly4 litStMv6 (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) 0 =
      ∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8, ∑ d : Fin 8,
        getSym84 sym84_7 a.val b.val c.val d.val * w a * w b * w c * w d := by
  have hstmv : ∀ (t : O8 (O8 (O8 (O8 ℕ)))) (s1 s2 : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (acc : ℕ),
      checkStMv t s1 s2 = true →
      sumWPoly4 s2 (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) acc =
      acc + (s1.map fun p =>
        match p with
        | (a, b, c, d, m) =>
          m * getSym84 t a b c d * gw8 w a * gw8 w b * gw8 w c * gw8 w d).sum := by
    intro t s1
    induction s1 with
    | nil =>
      intro s2 acc h; cases s2 with
      | nil => simp [sumWPoly4]
      | cons _ _ => simp [checkStMv] at h
    | cons p1 tl1 ih =>
      intro s2 acc h; cases s2 with
      | nil => simp [checkStMv] at h
      | cons p2 tl2 =>
        rcases p1 with ⟨a1, b1, c1, d1, m1⟩
        rcases p2 with ⟨a2, b2, c2, d2, mv2⟩
        simp only [checkStMv, Bool.and_eq_true, Nat.beq_eq] at h
        obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hmv⟩, htl⟩ := h
        simp only [sumWPoly4, List.map_cons, List.sum_cons, ih tl2 _ htl, ← hmv, getSym84, gw8]
        exact Nat.add_assoc _ _ _
  rw [hstmv sym84_7 states170WithMult litStMv6 0 ok_stmv6, zero_add]
  let sort4 := sort4Fin8
  have hgw : ∀ x : Fin 8, gw8 w x.val = w x := fun x => by fin_cases x <;> rfl
  have hsym7 := sym84_adj_swaps sym84_7 ok_sym84_sp_7
  have hsp7 := sym84_sp_of sym84_7 ok_sym84_sp_7
  have hterm_sort : ∀ a b c d : Fin 8,
      getSym84 sym84_7 a.val b.val c.val d.val * w a * w b * w c * w d =
      let p := sort4 a b c d
      getSym84 sym84_7 p.1.val p.2.1.val p.2.2.1.val p.2.2.2.val *
        w p.1 * w p.2.1 * w p.2.2.1 * w p.2.2.2 := by
    intro a b c d
    let F (x y z u : Fin 8) : ℕ := getSym84 sym84_7 x.val y.val z.val u.val * w x * w y * w z * w u
    have hsw01 : ∀ x y z u : Fin 8, F x y z u = F y x z u := fun x y z u => by
      dsimp only [F]; rw [(hsym7 x y z u).1]; ring
    have hsw12 : ∀ x y z u : Fin 8, F x y z u = F x z y u := fun x y z u => by
      dsimp only [F]; rw [(hsym7 x y z u).2.1]; ring
    have hsw23 : ∀ x y z u : Fin 8, F x y z u = F x y u z := fun x y z u => by
      dsimp only [F]; rw [(hsym7 x y z u).2.2]; ring
    have hsw02 : ∀ x y z u : Fin 8, F x y z u = F z y x u := fun x y z u => by
      rw [hsw01, hsw12, hsw01]
    have hsw13 : ∀ x y z u : Fin 8, F x y z u = F x u z y := fun x y z u => by
      rw [hsw12, hsw23, hsw12]
    let p1 := if a.val ≤ b.val then (a, b) else (b, a)
    let p2 := if c.val ≤ d.val then (c, d) else (d, c)
    let p3 := if p1.1.val ≤ p2.1.val then (p1.1, p2.1) else (p2.1, p1.1)
    let p4 := if p1.2.val ≤ p2.2.val then (p1.2, p2.2) else (p2.2, p1.2)
    let p5 := if p4.1.val ≤ p3.2.val then (p4.1, p3.2) else (p3.2, p4.1)
    have h1 : F a b c d = F p1.1 p1.2 c d := by
      dsimp only [p1]; by_cases h : a.val ≤ b.val
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte]; exact hsw01 _ _ _ _
    have h2 : F p1.1 p1.2 c d = F p1.1 p1.2 p2.1 p2.2 := by
      dsimp only [p2]; by_cases h : c.val ≤ d.val
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte]; exact hsw23 _ _ _ _
    have h3 : F p1.1 p1.2 p2.1 p2.2 = F p3.1 p1.2 p3.2 p2.2 := by
      dsimp only [p3]; by_cases h : p1.1.val ≤ p2.1.val
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte]; exact hsw02 _ _ _ _
    have h4 : F p3.1 p1.2 p3.2 p2.2 = F p3.1 p4.1 p3.2 p4.2 := by
      dsimp only [p4]; by_cases h : p1.2.val ≤ p2.2.val
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte]; exact hsw13 _ _ _ _
    have h5 : F p3.1 p4.1 p3.2 p4.2 = F p3.1 p5.1 p5.2 p4.2 := by
      dsimp only [p5]; by_cases h : p4.1.val ≤ p3.2.val
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte]; exact hsw12 _ _ _ _
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
  -- Structural (zero-heavy-decide) proofs of `hsort_ord`, `hsort_in_orbit`, `horbit_sort`, `horbit_card`
  have hsort_ord : ∀ q : Fin 8 × Fin 8 × Fin 8 × Fin 8,
      let p := sort4 q.1 q.2.1 q.2.2.1 q.2.2.2
      p.1.val ≤ p.2.1.val ∧ p.2.1.val ≤ p.2.2.1.val ∧ p.2.2.1.val ≤ p.2.2.2.val := by
    rintro ⟨a, b, c, d⟩
    dsimp only [sort4, sort4Fin8]
    set p1 := if a.val ≤ b.val then (a, b) else (b, a)
    set p2 := if c.val ≤ d.val then (c, d) else (d, c)
    set p3 := if p1.1.val ≤ p2.1.val then (p1.1, p2.1) else (p2.1, p1.1)
    set p4 := if p1.2.val ≤ p2.2.val then (p1.2, p2.2) else (p2.2, p1.2)
    set p5 := if p4.1.val ≤ p3.2.val then (p4.1, p3.2) else (p3.2, p4.1)
    have h1 : p1.1.val ≤ p1.2.val := by dsimp only [p1]; split_ifs <;> dsimp only <;> omega
    have h2 : p2.1.val ≤ p2.2.val := by dsimp only [p2]; split_ifs <;> dsimp only <;> omega
    have h3 : p3.1.val ≤ p3.2.val ∧ p3.1.val ≤ p1.1.val ∧ p3.1.val ≤ p2.1.val ∧
        (p3.2.val = p1.1.val ∨ p3.2.val = p2.1.val) := by
      dsimp only [p3]; split_ifs <;> dsimp only <;> omega
    have h4 : p4.1.val ≤ p4.2.val ∧ p1.2.val ≤ p4.2.val ∧ p2.2.val ≤ p4.2.val ∧
        (p4.1.val = p1.2.val ∨ p4.1.val = p2.2.val) := by
      dsimp only [p4]; split_ifs <;> dsimp only <;> omega
    have h5 : p5.1.val ≤ p5.2.val ∧
        (p5.1.val = p4.1.val ∧ p5.2.val = p3.2.val ∨ p5.1.val = p3.2.val ∧ p5.2.val = p4.1.val) := by
      dsimp only [p5]; split_ifs <;> dsimp only <;> omega
    exact ⟨by omega, h5.1, by omega⟩
  have hms01 : ∀ x y z u : Fin 8, ([x, y, z, u] : List (Fin 8)).Perm [y, x, z, u] :=
    fun x y z u => List.Perm.swap y x [z, u]
  have hms12 : ∀ x y z u : Fin 8, ([x, y, z, u] : List (Fin 8)).Perm [x, z, y, u] :=
    fun x y z u => (List.Perm.swap z y [u]).cons x
  have hms23 : ∀ x y z u : Fin 8, ([x, y, z, u] : List (Fin 8)).Perm [x, y, u, z] :=
    fun x y z u => ((List.Perm.swap u z []).cons y).cons x
  have hms02 : ∀ x y z u : Fin 8, ([x, y, z, u] : List (Fin 8)).Perm [z, y, x, u] :=
    fun x y z u => (hms01 x y z u).trans ((hms12 y x z u).trans (hms01 y z x u))
  have hms13 : ∀ x y z u : Fin 8, ([x, y, z, u] : List (Fin 8)).Perm [x, u, z, y] :=
    fun x y z u => (hms12 x y z u).trans ((hms23 x z y u).trans (hms12 x z u y))
  have hsort_perm : ∀ a b c d : Fin 8,
      let p := sort4Fin8 a b c d
      ([a, b, c, d] : List (Fin 8)).Perm [p.1, p.2.1, p.2.2.1, p.2.2.2] := by
    intro a b c d
    dsimp only [sort4Fin8]
    set p1 := if a.val ≤ b.val then (a, b) else (b, a)
    set p2 := if c.val ≤ d.val then (c, d) else (d, c)
    set p3 := if p1.1.val ≤ p2.1.val then (p1.1, p2.1) else (p2.1, p1.1)
    set p4 := if p1.2.val ≤ p2.2.val then (p1.2, p2.2) else (p2.2, p1.2)
    set p5 := if p4.1.val ≤ p3.2.val then (p4.1, p3.2) else (p3.2, p4.1)
    have h1 : ([a, b, c, d] : List (Fin 8)).Perm [p1.1, p1.2, c, d] := by
      dsimp only [p1]; split_ifs
      · exact List.Perm.refl _
      · exact hms01 _ _ _ _
    have h2 : ([p1.1, p1.2, c, d] : List (Fin 8)).Perm [p1.1, p1.2, p2.1, p2.2] := by
      dsimp only [p2]; split_ifs
      · exact List.Perm.refl _
      · exact hms23 _ _ _ _
    have h3 : ([p1.1, p1.2, p2.1, p2.2] : List (Fin 8)).Perm [p3.1, p1.2, p3.2, p2.2] := by
      dsimp only [p3]; split_ifs
      · exact List.Perm.refl _
      · exact hms02 _ _ _ _
    have h4 : ([p3.1, p1.2, p3.2, p2.2] : List (Fin 8)).Perm [p3.1, p4.1, p3.2, p4.2] := by
      dsimp only [p4]; split_ifs
      · exact List.Perm.refl _
      · exact hms13 _ _ _ _
    have h5 : ([p3.1, p4.1, p3.2, p4.2] : List (Fin 8)).Perm [p3.1, p5.1, p5.2, p4.2] := by
      dsimp only [p5]; split_ifs
      · exact List.Perm.refl _
      · exact hms12 _ _ _ _
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
  have horb_swap01 : ∀ x y z u q, q ∈ orbit24List x y z u ↔ q ∈ orbit24List y x z u := fun x y z u q => by
    simp only [orbit24List, List.mem_cons, List.not_mem_nil, or_false]
    constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have horb_swap12 : ∀ x y z u q, q ∈ orbit24List x y z u ↔ q ∈ orbit24List x z y u := fun x y z u q => by
    simp only [orbit24List, List.mem_cons, List.not_mem_nil, or_false]
    constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have horb_swap23 : ∀ x y z u q, q ∈ orbit24List x y z u ↔ q ∈ orbit24List x y u z := fun x y z u q => by
    simp only [orbit24List, List.mem_cons, List.not_mem_nil, or_false]
    constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have horb_swap02 : ∀ x y z u q, q ∈ orbit24List x y z u ↔ q ∈ orbit24List z y x u := fun x y z u q =>
    (horb_swap01 x y z u q).trans ((horb_swap12 y x z u q).trans (horb_swap01 y z x u q))
  have horb_swap13 : ∀ x y z u q, q ∈ orbit24List x y z u ↔ q ∈ orbit24List x u z y := fun x y z u q =>
    (horb_swap12 x y z u q).trans ((horb_swap23 x z y u q).trans (horb_swap12 x z u y q))
  have hsort_in_orbit : ∀ q : Fin 8 × Fin 8 × Fin 8 × Fin 8,
      let p := sort4Fin8 q.1 q.2.1 q.2.2.1 q.2.2.2
      q ∈ orbit24List p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    rintro ⟨a, b, c, d⟩
    dsimp only [sort4Fin8]
    set p1 := if a.val ≤ b.val then (a, b) else (b, a)
    set p2 := if c.val ≤ d.val then (c, d) else (d, c)
    set p3 := if p1.1.val ≤ p2.1.val then (p1.1, p2.1) else (p2.1, p1.1)
    set p4 := if p1.2.val ≤ p2.2.val then (p1.2, p2.2) else (p2.2, p1.2)
    set p5 := if p4.1.val ≤ p3.2.val then (p4.1, p3.2) else (p3.2, p4.1)
    have h0 : (a, b, c, d) ∈ orbit24List a b c d := by simp [orbit24List]
    have h1 : (a, b, c, d) ∈ orbit24List p1.1 p1.2 c d := by
      dsimp only [p1]; split_ifs
      · exact h0
      · exact (horb_swap01 _ _ _ _ _).mp h0
    have h2 : (a, b, c, d) ∈ orbit24List p1.1 p1.2 p2.1 p2.2 := by
      dsimp only [p2]; split_ifs
      · exact h1
      · exact (horb_swap23 _ _ _ _ _).mp h1
    have h3 : (a, b, c, d) ∈ orbit24List p3.1 p1.2 p3.2 p2.2 := by
      dsimp only [p3]; split_ifs
      · exact h2
      · exact (horb_swap02 _ _ _ _ _).mp h2
    have h4 : (a, b, c, d) ∈ orbit24List p3.1 p4.1 p3.2 p4.2 := by
      dsimp only [p4]; split_ifs
      · exact h3
      · exact (horb_swap13 _ _ _ _ _).mp h3
    dsimp only [p5]; split_ifs
    · exact h4
    · exact (horb_swap12 _ _ _ _ _).mp h4
  have horbit_perm : ∀ a b c d : Fin 8, ∀ q ∈ orbit24List a b c d,
      ([q.1, q.2.1, q.2.2.1, q.2.2.2] : List (Fin 8)).Perm [a, b, c, d] := by
    intro a b c d q hq
    simp only [orbit24List, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | hq
    · exact List.Perm.refl _
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Multiset.coe_eq_coe.mp (by ext t; simp only [Multiset.coe_count, List.count_cons, List.count_nil]; ring)
  have horbit_sort : ∀ a b c d : Fin 8,
      a.val ≤ b.val → b.val ≤ c.val → c.val ≤ d.val →
      ∀ q ∈ orbit24List a b c d, sort4Fin8 q.1 q.2.1 q.2.2.1 q.2.2.2 = (a, b, c, d) := by
    intro a b c d hab hbc hcd q hq
    set p := sort4Fin8 q.1 q.2.1 q.2.2.1 q.2.2.2
    have hperm : ([p.1, p.2.1, p.2.2.1, p.2.2.2] : List (Fin 8)).Perm [a, b, c, d] :=
      (hsort_perm q.1 q.2.1 q.2.2.1 q.2.2.2).symm.trans (horbit_perm a b c d q hq)
    have hp_ord : p.1.val ≤ p.2.1.val ∧ p.2.1.val ≤ p.2.2.1.val ∧ p.2.2.1.val ≤ p.2.2.2.val := hsort_ord q
    have hmin_eq : ∀ {x y : Fin 8} {l1 l2 : List (Fin 8)},
        (∀ t ∈ l1, x.val ≤ t.val) → (∀ t ∈ l2, y.val ≤ t.val) → (x :: l1).Perm (y :: l2) →
        x = y ∧ l1.Perm l2 := by
      intro x y l1 l2 hx hy hp
      have h1 : x ∈ y :: l2 := hp.subset List.mem_cons_self
      have h2 : y ∈ x :: l1 := hp.symm.subset List.mem_cons_self
      have hxy : x.val ≤ y.val := by rcases List.mem_cons.mp h2 with rfl | h; exact le_rfl; exact hx y h
      have hyx : y.val ≤ x.val := by rcases List.mem_cons.mp h1 with rfl | h; exact le_rfl; exact hy x h
      have heq : x = y := Fin.ext (le_antisymm hxy hyx)
      subst heq
      exact ⟨rfl, hp.cons_inv⟩
    obtain ⟨he1, hp1⟩ := hmin_eq
      (fun t ht => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> omega)
      (fun t ht => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> omega)
      hperm
    obtain ⟨he2, hp2⟩ := hmin_eq
      (fun t ht => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl <;> omega)
      (fun t ht => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl <;> omega)
      hp1
    obtain ⟨he3, hp3⟩ := hmin_eq
      (fun t ht => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht; omega)
      (fun t ht => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht; omega)
      hp2
    have he4 : p.2.2.2 = d := List.singleton_perm_singleton.mp hp3
    exact Prod.ext he1 (Prod.ext he2 (Prod.ext he3 he4))
  have hlift_card : ∀ (p0 p1 p2 p3 : Fin 4) (φ : Fin 4 → Fin 8),
      (∀ i j : Fin 4, i ∈ ([p0, p1, p2, p3] : List (Fin 4)) → j ∈ ([p0, p1, p2, p3] : List (Fin 4)) →
        φ i = φ j → i = j) →
      (orbit24List (φ p0) (φ p1) (φ p2) (φ p3)).toFinset.card = (orbit24Fin4 p0 p1 p2 p3).toFinset.card := by
    intro p0 p1 p2 p3 φ hinj
    let F (q : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Fin 8 × Fin 8 × Fin 8 × Fin 8 :=
      (φ q.1, φ q.2.1, φ q.2.2.1, φ q.2.2.2)
    have hmap : orbit24List (φ p0) (φ p1) (φ p2) (φ p3) = (orbit24Fin4 p0 p1 p2 p3).map F := rfl
    have hcoords : ∀ q ∈ orbit24Fin4 p0 p1 p2 p3,
        q.1 ∈ ([p0, p1, p2, p3] : List (Fin 4)) ∧ q.2.1 ∈ ([p0, p1, p2, p3] : List (Fin 4)) ∧
        q.2.2.1 ∈ ([p0, p1, p2, p3] : List (Fin 4)) ∧ q.2.2.2 ∈ ([p0, p1, p2, p3] : List (Fin 4)) := by
      intro q hq
      simp only [orbit24Fin4, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp
    have htf : (orbit24List (φ p0) (φ p1) (φ p2) (φ p3)).toFinset =
        (orbit24Fin4 p0 p1 p2 p3).toFinset.image F := by
      ext x; simp [hmap]
    rw [htf]
    refine Finset.card_image_of_injOn fun q1 hq1 q2 hq2 hF => ?_
    have hc1 := hcoords q1 (List.mem_toFinset.mp hq1)
    have hc2 := hcoords q2 (List.mem_toFinset.mp hq2)
    simp only [F, Prod.mk.injEq] at hF
    exact Prod.ext (hinj _ _ hc1.1 hc2.1 hF.1)
      (Prod.ext (hinj _ _ hc1.2.1 hc2.2.1 hF.2.1)
        (Prod.ext (hinj _ _ hc1.2.2.1 hc2.2.2.1 hF.2.2.1)
          (hinj _ _ hc1.2.2.2 hc2.2.2.2 hF.2.2.2)))
  have horbit_card : ∀ a b c d : Fin 8,
      a.val ≤ b.val → b.val ≤ c.val → c.val ≤ d.val →
      (orbit24List a b c d).toFinset.card =
      (if a.val = d.val then 1
       else if a.val = c.val ∨ b.val = d.val then 4
       else if a.val = b.val ∧ c.val = d.val then 6
       else if a.val = b.val ∨ b.val = c.val ∨ c.val = d.val then 12
       else 24) := by
    intro a b c d hab hbc hcd
    let φ : Fin 4 → Fin 8 := ![a, b, c, d]
    have hφ0 : φ 0 = a := rfl
    have hφ1 : φ 1 = b := rfl
    have hφ2 : φ 2 = c := rfl
    have hφ3 : φ 3 = d := rfl
    by_cases h1 : a = b <;> by_cases h2 : b = c <;> by_cases h3 : c = d
    · -- `a = b = c = d`
      subst h1 h2 h3
      have hite : (if a.val = a.val then 1 else if a.val = a.val ∨ a.val = a.val then 4
          else if a.val = a.val ∧ a.val = a.val then 6
          else if a.val = a.val ∨ a.val = a.val ∨ a.val = a.val then 12 else 24) = 1 := by simp
      rw [hite]
      have heqL : orbit24List a a a a = orbit24List (φ 0) (φ 0) (φ 0) (φ 0) := rfl
      rw [heqL]
      exact (hlift_card 0 0 0 0 φ (fun i j hi hj _ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
        rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;> rfl)).trans orbit24_card_0000
    · -- `a = b = c < d`
      have hne : a ≠ d := fun h => h3 ((h1.trans h2).symm.trans h)
      have hcd' : c.val ≠ d.val := Fin.val_ne_of_ne h3
      have hite : (if a.val = d.val then 1 else if a.val = c.val ∨ b.val = d.val then 4
          else if a.val = b.val ∧ c.val = d.val then 6
          else if a.val = b.val ∨ b.val = c.val ∨ c.val = d.val then 12 else 24) = 4 := by
        have : a.val = c.val := congrArg Fin.val (h1.trans h2)
        simp [this, hcd']
      rw [hite]
      have heqL : orbit24List a b c d = orbit24List (φ 0) (φ 0) (φ 0) (φ 3) := by
        rw [hφ0, hφ3, h1, h2]
      rw [heqL]
      exact (hlift_card 0 0 0 3 φ (fun i j hi hj hφ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
        rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
          first | rfl | (rw [hφ0, hφ3] at hφ; exact absurd hφ hne) | (rw [hφ3, hφ0] at hφ; exact absurd hφ.symm hne))).trans orbit24_card_0003
    · -- `a = b < c = d`
      have hne : a ≠ c := fun h => h2 (h1.symm.trans h)
      have hne_bd : b.val ≠ d.val := by have := congrArg Fin.val h1; have := congrArg Fin.val h3; have := Fin.val_ne_of_ne hne; omega
      have hite : (if a.val = d.val then 1 else if a.val = c.val ∨ b.val = d.val then 4
          else if a.val = b.val ∧ c.val = d.val then 6
          else if a.val = b.val ∨ b.val = c.val ∨ c.val = d.val then 12 else 24) = 6 := by
        simp [hne_bd, congrArg Fin.val h1, congrArg Fin.val h3]
      rw [hite]
      have heqL : orbit24List a b c d = orbit24List (φ 0) (φ 0) (φ 2) (φ 2) := by
        rw [hφ0, hφ2, h1, h3]
      rw [heqL]
      exact (hlift_card 0 0 2 2 φ (fun i j hi hj hφ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
        rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
          first | rfl | (rw [hφ0, hφ2] at hφ; exact absurd hφ hne) | (rw [hφ2, hφ0] at hφ; exact absurd hφ.symm hne))).trans orbit24_card_0022
    · -- `a = b < c < d`
      have hac : a ≠ c := fun h => h2 (h1.symm.trans h)
      have had : a ≠ d := fun h => by have := Fin.val_ne_of_ne hac; have := congrArg Fin.val h; omega
      have hcd' : c ≠ d := h3
      have hite : (if a.val = d.val then 1 else if a.val = c.val ∨ b.val = d.val then 4
          else if a.val = b.val ∧ c.val = d.val then 6
          else if a.val = b.val ∨ b.val = c.val ∨ c.val = d.val then 12 else 24) = 12 := by
        have h1v := congrArg Fin.val h1; have h2v := Fin.val_ne_of_ne h2; have h3v := Fin.val_ne_of_ne h3
        split_ifs <;> omega
      rw [hite]
      have heqL : orbit24List a b c d = orbit24List (φ 0) (φ 0) (φ 2) (φ 3) := by
        rw [hφ0, hφ2, hφ3, h1]
      rw [heqL]
      exact (hlift_card 0 0 2 3 φ (fun i j hi hj hφ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
        rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
          first | rfl | (rw [hφ0, hφ2] at hφ; exact absurd hφ hac) | (rw [hφ2, hφ0] at hφ; exact absurd hφ.symm hac) |
                  (rw [hφ0, hφ3] at hφ; exact absurd hφ had) | (rw [hφ3, hφ0] at hφ; exact absurd hφ.symm had) |
                  (rw [hφ2, hφ3] at hφ; exact absurd hφ hcd') | (rw [hφ3, hφ2] at hφ; exact absurd hφ.symm hcd'))).trans orbit24_card_0023
    · -- `a < b = c = d`
      have hab' : a ≠ b := h1
      have hite : (if a.val = d.val then 1 else if a.val = c.val ∨ b.val = d.val then 4
          else if a.val = b.val ∧ c.val = d.val then 6
          else if a.val = b.val ∨ b.val = c.val ∨ c.val = d.val then 12 else 24) = 4 := by
        have h1v := Fin.val_ne_of_ne h1; have h2v := congrArg Fin.val h2; have h3v := congrArg Fin.val h3
        split_ifs <;> omega
      rw [hite]
      have heqL : orbit24List a b c d = orbit24List (φ 0) (φ 1) (φ 1) (φ 1) := by
        rw [hφ0, hφ1, h2, h3]
      rw [heqL]
      exact (hlift_card 0 1 1 1 φ (fun i j hi hj hφ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
        rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
          first | rfl | (rw [hφ0, hφ1] at hφ; exact absurd hφ hab') | (rw [hφ1, hφ0] at hφ; exact absurd hφ.symm hab'))).trans orbit24_card_0111
    · -- `a < b = c < d`
      have hab' : a ≠ b := h1
      have hbd' : b ≠ d := fun h => h3 (h2.symm.trans h)
      have had' : a ≠ d := fun h => by have := Fin.val_ne_of_ne h1; have := congrArg Fin.val h; omega
      have hite : (if a.val = d.val then 1 else if a.val = c.val ∨ b.val = d.val then 4
          else if a.val = b.val ∧ c.val = d.val then 6
          else if a.val = b.val ∨ b.val = c.val ∨ c.val = d.val then 12 else 24) = 12 := by
        have h1v := Fin.val_ne_of_ne h1; have h2v := congrArg Fin.val h2; have h3v := Fin.val_ne_of_ne h3
        split_ifs <;> omega
      rw [hite]
      have heqL : orbit24List a b c d = orbit24List (φ 0) (φ 1) (φ 1) (φ 3) := by
        rw [hφ0, hφ1, hφ3, h2]
      rw [heqL]
      exact (hlift_card 0 1 1 3 φ (fun i j hi hj hφ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
        rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
          first | rfl | (rw [hφ0, hφ1] at hφ; exact absurd hφ hab') | (rw [hφ1, hφ0] at hφ; exact absurd hφ.symm hab') |
                  (rw [hφ1, hφ3] at hφ; exact absurd hφ hbd') | (rw [hφ3, hφ1] at hφ; exact absurd hφ.symm hbd') |
                  (rw [hφ0, hφ3] at hφ; exact absurd hφ had') | (rw [hφ3, hφ0] at hφ; exact absurd hφ.symm had'))).trans orbit24_card_0113
    · -- `a < b < c = d`
      have hab' : a ≠ b := h1
      have hbc' : b ≠ c := h2
      have hac' : a ≠ c := fun h => by have := Fin.val_ne_of_ne h1; have := congrArg Fin.val h; omega
      have hite : (if a.val = d.val then 1 else if a.val = c.val ∨ b.val = d.val then 4
          else if a.val = b.val ∧ c.val = d.val then 6
          else if a.val = b.val ∨ b.val = c.val ∨ c.val = d.val then 12 else 24) = 12 := by
        have h1v := Fin.val_ne_of_ne h1; have h2v := Fin.val_ne_of_ne h2; have h3v := congrArg Fin.val h3
        split_ifs <;> omega
      rw [hite]
      have heqL : orbit24List a b c d = orbit24List (φ 0) (φ 1) (φ 2) (φ 2) := by
        rw [hφ0, hφ1, hφ2, h3]
      rw [heqL]
      exact (hlift_card 0 1 2 2 φ (fun i j hi hj hφ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
        rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
          first | rfl | (rw [hφ0, hφ1] at hφ; exact absurd hφ hab') | (rw [hφ1, hφ0] at hφ; exact absurd hφ.symm hab') |
                  (rw [hφ1, hφ2] at hφ; exact absurd hφ hbc') | (rw [hφ2, hφ1] at hφ; exact absurd hφ.symm hbc') |
                  (rw [hφ0, hφ2] at hφ; exact absurd hφ hac') | (rw [hφ2, hφ0] at hφ; exact absurd hφ.symm hac'))).trans orbit24_card_0122
    · -- `a < b < c < d`
      have hab' : a ≠ b := h1
      have hbc' : b ≠ c := h2
      have hcd' : c ≠ d := h3
      have hac' : a ≠ c := fun h => by have := Fin.val_ne_of_ne h1; have := congrArg Fin.val h; omega
      have had' : a ≠ d := fun h => by have := Fin.val_ne_of_ne h1; have := congrArg Fin.val h; omega
      have hbd' : b ≠ d := fun h => by have := Fin.val_ne_of_ne h2; have := congrArg Fin.val h; omega
      have hite : (if a.val = d.val then 1 else if a.val = c.val ∨ b.val = d.val then 4
          else if a.val = b.val ∧ c.val = d.val then 6
          else if a.val = b.val ∨ b.val = c.val ∨ c.val = d.val then 12 else 24) = 24 := by
        have h1v := Fin.val_ne_of_ne h1; have h2v := Fin.val_ne_of_ne h2; have h3v := Fin.val_ne_of_ne h3
        split_ifs <;> omega
      rw [hite]
      have heqL : orbit24List a b c d = orbit24List (φ 0) (φ 1) (φ 2) (φ 3) := rfl
      rw [heqL]
      exact (hlift_card 0 1 2 3 φ (fun i j hi hj hφ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
        rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
          first | rfl | (rw [hφ0, hφ1] at hφ; exact absurd hφ hab') | (rw [hφ1, hφ0] at hφ; exact absurd hφ.symm hab') |
                  (rw [hφ1, hφ2] at hφ; exact absurd hφ hbc') | (rw [hφ2, hφ1] at hφ; exact absurd hφ.symm hbc') |
                  (rw [hφ2, hφ3] at hφ; exact absurd hφ hcd') | (rw [hφ3, hφ2] at hφ; exact absurd hφ.symm hcd') |
                  (rw [hφ0, hφ2] at hφ; exact absurd hφ hac') | (rw [hφ2, hφ0] at hφ; exact absurd hφ.symm hac') |
                  (rw [hφ0, hφ3] at hφ; exact absurd hφ had') | (rw [hφ3, hφ0] at hφ; exact absurd hφ.symm had') |
                  (rw [hφ1, hφ3] at hφ; exact absurd hφ hbd') | (rw [hφ3, hφ1] at hφ; exact absurd hφ.symm hbd'))).trans orbit24_card_0123
  have horbit : ∀ a b c d : Fin 8,
      a.val ≤ b.val → b.val ≤ c.val → c.val ≤ d.val →
      ((Finset.univ : Finset (Fin 8 × Fin 8 × Fin 8 × Fin 8)).filter
        (fun q => sort4 q.1 q.2.1 q.2.2.1 q.2.2.2 = (a, b, c, d))).card =
      (if a.val = d.val then 1
       else if a.val = c.val ∨ b.val = d.val then 4
       else if a.val = b.val ∧ c.val = d.val then 6
       else if a.val = b.val ∨ b.val = c.val ∨ c.val = d.val then 12
       else 24) := by
    intro a b c d hab hbc hcd
    have heq : (Finset.univ : Finset (Fin 8 × Fin 8 × Fin 8 × Fin 8)).filter
        (fun q => sort4 q.1 q.2.1 q.2.2.1 q.2.2.2 = (a, b, c, d)) = (orbit24List a b c d).toFinset := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
      exact ⟨fun h => by have := hsort_in_orbit q; dsimp only [sort4] at h; rwa [h] at this,
             fun h => horbit_sort a b c d hab hbc hcd q h⟩
    rw [heq]
    exact horbit_card a b c d hab hbc hcd
  -- Rewrite the RHS sum by fibers of `sort4`
  have hRHS_eq :
      (∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8, ∑ d : Fin 8,
        getSym84 sym84_7 a.val b.val c.val d.val * w a * w b * w c * w d) =
      ∑ p ∈ (Finset.univ : Finset (Fin 8 × Fin 8 × Fin 8 × Fin 8)).filter
        (fun p => p.1.val ≤ p.2.1.val ∧ p.2.1.val ≤ p.2.2.1.val ∧ p.2.2.1.val ≤ p.2.2.2.val ∧
                  pop3 (xor3 (xor3 p.1.val p.2.1.val) (xor3 p.2.2.1.val p.2.2.2.val)) % 2 = 0),
        (if p.1.val = p.2.2.2.val then 1
         else if p.1.val = p.2.2.1.val ∨ p.2.1.val = p.2.2.2.val then 4
         else if p.1.val = p.2.1.val ∧ p.2.2.1.val = p.2.2.2.val then 6
         else if p.1.val = p.2.1.val ∨ p.2.1.val = p.2.2.1.val ∨ p.2.2.1.val = p.2.2.2.val then 12
         else 24) * getSym84 sym84_7 p.1.val p.2.1.val p.2.2.1.val p.2.2.2.val *
          w p.1 * w p.2.1 * w p.2.2.1 * w p.2.2.2 := by
    have hprod4 :
        (∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8, ∑ d : Fin 8,
          getSym84 sym84_7 a.val b.val c.val d.val * w a * w b * w c * w d) =
        ∑ q : Fin 8 × Fin 8 × Fin 8 × Fin 8,
          let p := sort4 q.1 q.2.1 q.2.2.1 q.2.2.2
          getSym84 sym84_7 p.1.val p.2.1.val p.2.2.1.val p.2.2.2.val *
            w p.1 * w p.2.1 * w p.2.2.1 * w p.2.2.2 := by
      symm
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => (hterm_sort a b c d).symm
    rw [hprod4]
    let fval (p : Fin 8 × Fin 8 × Fin 8 × Fin 8) : ℕ :=
      getSym84 sym84_7 p.1.val p.2.1.val p.2.2.1.val p.2.2.2.val *
        w p.1 * w p.2.1 * w p.2.2.1 * w p.2.2.2
    let S_all : Finset (Fin 8 × Fin 8 × Fin 8 × Fin 8) :=
      Finset.univ.filter (fun p => p.1.val ≤ p.2.1.val ∧ p.2.1.val ≤ p.2.2.1.val ∧ p.2.2.1.val ≤ p.2.2.2.val)
    have hfib : (∑ q : Fin 8 × Fin 8 × Fin 8 × Fin 8, fval (sort4 q.1 q.2.1 q.2.2.1 q.2.2.2)) =
        ∑ p ∈ S_all,
          ((Finset.univ : Finset (Fin 8 × Fin 8 × Fin 8 × Fin 8)).filter
            (fun q => sort4 q.1 q.2.1 q.2.2.1 q.2.2.2 = p)).card * fval p := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S_all)
        (g := fun q => sort4 q.1 q.2.1 q.2.2.1 q.2.2.2)
        (fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsort_ord q⟩)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_congr rfl (fun q hq => by rw [(Finset.mem_filter.mp hq).2]),
          Finset.sum_const, smul_eq_mul]
    rw [hfib]
    have hfilt :
        (Finset.univ : Finset (Fin 8 × Fin 8 × Fin 8 × Fin 8)).filter
          (fun p => p.1.val ≤ p.2.1.val ∧ p.2.1.val ≤ p.2.2.1.val ∧ p.2.2.1.val ≤ p.2.2.2.val ∧
                    pop3 (xor3 (xor3 p.1.val p.2.1.val) (xor3 p.2.2.1.val p.2.2.2.val)) % 2 = 0) ⊆ S_all := by
      intro p hp
      simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
    rw [← Finset.sum_subset hfilt]
    · refine Finset.sum_congr rfl fun p hp => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [horbit p.1 p.2.1 p.2.2.1 p.2.2.2 hp.1 hp.2.1 hp.2.2.1]
      dsimp only [fval]; ring
    · intro p hp hnot
      simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hp hnot
      have hodd : pop3 (xor3 (xor3 p.1.val p.2.1.val) (xor3 p.2.2.1.val p.2.2.2.val)) % 2 ≠ 0 :=
        fun hev => hnot ⟨hp.1, hp.2.1, hp.2.2, hev⟩
      have hz := (hsp7 p.1 p.2.1 p.2.2.1 p.2.2.2).1 hp hodd
      dsimp only [fval]; rw [hz]; simp only [zero_mul, mul_zero]
  rw [hRHS_eq]
  -- Compare the list sum over `states170WithMult` with the `Finset` sum over sorted even-parity tuples
  let states170Fin : List (Fin 8 × Fin 8 × Fin 8 × Fin 8) :=
    (List.finRange 8).flatMap fun a =>
    ((List.finRange 8).filter (fun b => a.val ≤ b.val)).flatMap fun b =>
    ((List.finRange 8).filter (fun c => b.val ≤ c.val)).flatMap fun c =>
    ((List.finRange 8).filter (fun d => c.val ≤ d.val &&
      Nat.beq (pop3 (xor3 (xor3 a.val b.val) (xor3 c.val d.val)) % 2) 0)).map fun d => (a, b, c, d)
  have hfin_map : states170Fin.map (fun p => (p.1.val, p.2.1.val, p.2.2.1.val, p.2.2.2.val)) = states170Gen := by
    decide +kernel
  have hfin_nodup : states170Fin.Nodup := by decide +kernel
  have hfin_toFinset : states170Fin.toFinset =
      (Finset.univ : Finset (Fin 8 × Fin 8 × Fin 8 × Fin 8)).filter
        (fun p => p.1.val ≤ p.2.1.val ∧ p.2.1.val ≤ p.2.2.1.val ∧ p.2.2.1.val ≤ p.2.2.2.val ∧
                  pop3 (xor3 (xor3 p.1.val p.2.1.val) (xor3 p.2.2.1.val p.2.2.2.val)) % 2 = 0) := by
    ext ⟨a, b, c, d⟩
    simp only [states170Fin, List.mem_toFinset, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_finRange, true_and, Finset.mem_filter, Finset.mem_univ, Prod.mk.injEq,
      decide_eq_true_eq, Bool.and_eq_true, Nat.beq_eq]
    constructor
    · rintro ⟨a', b', h1, c', h2, d', ⟨h3, h4⟩, rfl, rfl, rfl, rfl⟩
      exact ⟨h1, h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨a, b, h1, c, h2, d, ⟨h3, h4⟩, rfl, rfl, rfl, rfl⟩
  have hmult_eq : ∀ a b c d : Fin 8,
      (cond (Nat.beq a.val d.val) 1 <|
       cond (Nat.beq a.val c.val || Nat.beq b.val d.val) 4 <|
       cond (Nat.beq a.val b.val && Nat.beq c.val d.val) 6 <|
       cond (Nat.beq a.val b.val || Nat.beq b.val c.val || Nat.beq c.val d.val) 12 24) =
      (if a.val = d.val then 1
       else if a.val = c.val ∨ b.val = d.val then 4
       else if a.val = b.val ∧ c.val = d.val then 6
       else if a.val = b.val ∨ b.val = c.val ∨ c.val = d.val then 12
       else 24) := fun a b c d => by
    simp only [Bool.cond_eq_ite, Nat.beq_eq, Bool.or_eq_true, Bool.and_eq_true, or_assoc]
  unfold states170WithMult
  rw [← hfin_map, List.map_map, List.map_map, ← hfin_toFinset, List.sum_toFinset _ hfin_nodup]
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  rcases p with ⟨a, b, c, d⟩
  dsimp only [Function.comp]
  rw [hgw a, hgw b, hgw c, hgw d, hmult_eq a b c d]

/-- Half-offset decomposition `-(x.val : ℤ) + 262144 * 5461 + 65536 ≡ 262144 * qHalf x + rHalf x [ZMOD 2^32]`. -/
private def qHalf (x : Word) : Fin 16384 :=
  ⟨(((-(x.val : ℤ) + 262144 * 5461 + 65536) % (2 ^ 32 : ℤ)) / 262144).toNat, by
    have h1 := Int.emod_nonneg (-(x.val : ℤ) + 262144 * 5461 + 65536) (by decide : (2 ^ 32 : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (-(x.val : ℤ) + 262144 * 5461 + 65536) (by decide : (0 : ℤ) < 2 ^ 32)
    omega⟩

private def rHalf (x : Word) : Fin 262144 :=
  ⟨(((-(x.val : ℤ) + 262144 * 5461 + 65536) % (2 ^ 32 : ℤ)) % 262144).toNat, by
    have h1 := Int.emod_nonneg ((-(x.val : ℤ) + 262144 * 5461 + 65536) % (2 ^ 32 : ℤ)) (by decide : (262144 : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos ((-(x.val : ℤ) + 262144 * 5461 + 65536) % (2 ^ 32 : ℤ)) (by decide : (0 : ℤ) < 262144)
    omega⟩

private theorem half_decomp (x : Word) :
    (-(x.val : ℤ) + 262144 * 5461 + 65536) % (2 ^ 32 : ℤ) =
      262144 * ((qHalf x).val : ℤ) + ((rHalf x).val : ℤ) := by
  unfold qHalf rHalf
  have h1 := Int.emod_nonneg (-(x.val : ℤ) + 262144 * 5461 + 65536) (by decide : (2 ^ 32 : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos (-(x.val : ℤ) + 262144 * 5461 + 65536) (by decide : (0 : ℤ) < 2 ^ 32)
  dsimp only
  omega

private def qrHalfEquiv : Word ≃ Fin 16384 × Fin 262144 :=
  Equiv.ofBijective (fun x => (qHalf x, rHalf x)) <|
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x₁ x₂ h => by
      have hq : ((qHalf x₁).val : ℤ) = ((qHalf x₂).val : ℤ) := congrArg (fun p => (p.1.val : ℤ)) h
      have hr : ((rHalf x₁).val : ℤ) = ((rHalf x₂).val : ℤ) := congrArg (fun p => (p.2.val : ℤ)) h
      have hm : (-(x₁.val : ℤ) + 262144 * 5461 + 65536) % (2 ^ 32 : ℤ) =
          (-(x₂.val : ℤ) + 262144 * 5461 + 65536) % (2 ^ 32 : ℤ) := by
        rw [half_decomp x₁, half_decomp x₂, hq, hr]
      have hx1 : (x₁.val : ℤ) < 2 ^ 32 := by exact_mod_cast x₁.isLt
      have hx2 : (x₂.val : ℤ) < 2 ^ 32 := by exact_mod_cast x₂.isLt
      apply Fin.ext; omega, by
      change Fintype.card (Fin (2 ^ 32)) = Fintype.card (Fin 16384 × Fin 262144)
      rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; norm_num⟩

private theorem half_widen (x : Word) {δ : ℕ} (hδ : δ < 262144) :
    let y : Word := x + ⟨δ, by omega⟩
    (qHalf x = qHalf y + (if 262144 ≤ (rHalf y).val + δ then 1 else 0)) ∧
    ((rHalf x).val = ((rHalf y).val + δ) % 262144) := by
  intro y
  have hy_val : (y.val : ℤ) % (2 ^ 32 : ℤ) = ((x.val : ℤ) + (δ : ℤ)) % (2 ^ 32 : ℤ) := by
    have : y.val = (x.val + δ) % 2 ^ 32 := by
      simp only [y, Fin.val_add]
    rw [this]; push_cast; exact Int.emod_emod _ _
  have hrel : (-(x.val : ℤ) + 262144 * 5461 + 65536) % (2 ^ 32 : ℤ) =
      (262144 * ((qHalf y).val : ℤ) + ((rHalf y).val : ℤ) + (δ : ℤ)) % (2 ^ 32 : ℤ) := by
    have hdy := half_decomp y
    have h1 : (-(x.val : ℤ) + 262144 * 5461 + 65536) % (2 ^ 32 : ℤ) =
        ((-(y.val : ℤ) + 262144 * 5461 + 65536) + (δ : ℤ)) % (2 ^ 32 : ℤ) := by
      have hsub : (-(x.val : ℤ) + 262144 * 5461 + 65536 - (-(y.val : ℤ) + 262144 * 5461 + 65536 + (δ : ℤ))) % (2 ^ 32 : ℤ) = 0 := by
        have : -(x.val : ℤ) + 262144 * 5461 + 65536 - (-(y.val : ℤ) + 262144 * 5461 + 65536 + (δ : ℤ)) =
            (y.val : ℤ) - ((x.val : ℤ) + (δ : ℤ)) := by ring
        rw [this, Int.sub_emod, hy_val, sub_self, Int.zero_emod]
      omega
    rw [h1, Int.add_emod, hdy, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ δ) (by omega : (δ : ℤ) < 2 ^ 32)]
  have hdx := half_decomp x
  set q := (qHalf y).val; set r := (rHalf y).val
  have hq : q < 16384 := (qHalf y).isLt
  have hr : r < 262144 := (rHalf y).isLt
  have hqx := (qHalf x).isLt; have hrx := (rHalf x).isLt
  by_cases hwrap : 262144 ≤ r + δ
  · simp only [hwrap, ↓reduceIte]
    have hmod : (262144 * (q : ℤ) + r + δ) % (2 ^ 32 : ℤ) =
        262144 * (((q + 1) % 16384 : ℕ) : ℤ) + ((r + δ - 262144 : ℕ) : ℤ) := by
      by_cases hqt : q + 1 < 16384
      · rw [Nat.mod_eq_of_lt hqt, Int.emod_eq_of_lt (by omega) (by omega)]; omega
      · have hq1 : (q + 1) % 16384 = 0 := by omega
        rw [hq1]
        have h2 : 262144 * (q : ℤ) + r + δ = ((r + δ - 262144 : ℕ) : ℤ) + 2 ^ 32 := by omega
        rw [h2, Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
        simp only [Nat.cast_zero, mul_zero, zero_add]
    rw [hmod] at hrel
    have heq : 262144 * ((qHalf x).val : ℤ) + ((rHalf x).val : ℤ) =
        262144 * (((q + 1) % 16384 : ℕ) : ℤ) + ((r + δ - 262144 : ℕ) : ℤ) := hdx.symm.trans hrel
    refine ⟨Fin.ext (by simp only [Fin.val_add, Fin.val_one]; dsimp only [q] at heq ⊢; omega), by omega⟩
  · simp only [hwrap, ↓reduceIte, add_zero]
    have hmod : (262144 * (q : ℤ) + r + δ) % (2 ^ 32 : ℤ) = 262144 * (q : ℤ) + r + δ :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod] at hrel
    have heq : 262144 * ((qHalf x).val : ℤ) + ((rHalf x).val : ℤ) = 262144 * (q : ℤ) + r + δ := hdx.symm.trans hrel
    refine ⟨Fin.ext (by dsimp only [q] at heq ⊢; omega), by omega⟩

private theorem pair_qr_from_half (y x : Word) :
    qWord (-(y.val : ℤ) - (x.val : ℤ)) =
      qHalf y + qHalf x + (if 262144 ≤ (rHalf y).val + (rHalf x).val then 1 else 0) ∧
    (rWord (-(y.val : ℤ) - (x.val : ℤ))).val = ((rHalf y).val + (rHalf x).val) % 262144 := by
  have hsum : (-(y.val : ℤ) - (x.val : ℤ) + 262144 * 10922 + 131072) % (2 ^ 32 : ℤ) =
      (262144 * (((qHalf y).val + (qHalf x).val : ℕ) : ℤ) + (((rHalf y).val + (rHalf x).val : ℕ) : ℤ)) % (2 ^ 32 : ℤ) := by
    have hsplit : -(y.val : ℤ) - (x.val : ℤ) + 262144 * 10922 + 131072 =
        (-(y.val : ℤ) + 262144 * 5461 + 65536) + (-(x.val : ℤ) + 262144 * 5461 + 65536) := by ring
    rw [hsplit, Int.add_emod, half_decomp y, half_decomp x]
    push_cast; congr 1; ring
  have ⟨hq, hr⟩ := qr_of_linear' hsum
  have hry := (rHalf y).isLt; have hrx := (rHalf x).isLt
  refine ⟨Fin.ext ?_, hr⟩
  rw [hq]
  by_cases h : 262144 ≤ (rHalf y).val + (rHalf x).val
  · simp only [h, ↓reduceIte, Fin.val_add, Fin.val_one]
    have hdiv : ((rHalf y).val + (rHalf x).val) / 262144 = 1 := by omega
    rw [hdiv]; omega
  · simp only [h, ↓reduceIte, add_zero, Fin.val_add]
    have hdiv : ((rHalf y).val + (rHalf x).val) / 262144 = 0 := by omega
    rw [hdiv]; omega

private theorem pair_loop_qr_from_half (y : Word) :
    qWord (-(y.val : ℤ) - (y.val : ℤ)) =
      2 * qHalf y + (if 131072 ≤ (rHalf y).val then 1 else 0) ∧
    (rWord (-(y.val : ℤ) - (y.val : ℤ))).val = (2 * (rHalf y).val) % 262144 := by
  have ⟨hq, hr⟩ := pair_qr_from_half y y
  have h1 : (262144 ≤ (rHalf y).val + (rHalf y).val) ↔ (131072 ≤ (rHalf y).val) := by omega
  have h2 : qHalf y + qHalf y = 2 * qHalf y := by ring
  rw [h2] at hq
  simp only [h1] at hq
  rw [show (rHalf y).val + (rHalf y).val = 2 * (rHalf y).val by omega] at hr
  exact ⟨hq, hr⟩

/-- Fourth-root Jensen inequality: `𝔼 x, qrt (f x) ≤ qrt (𝔼 x, f x)` for `f ≥ 0`. -/
private theorem expect_qrt_le {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (𝔼 x, qrt (f x)) ≤ qrt (𝔼 x, f x) := by
  have hnn : 0 ≤ 𝔼 x, qrt (f x) := Finset.expect_nonneg fun x _ => qrt_nonneg _
  have hpow4 : (𝔼 x, qrt (f x)) ^ 4 ≤ 𝔼 x, f x := by
    have h1 : (𝔼 x, qrt (f x)) ^ 2 ≤ 𝔼 x, (qrt (f x)) ^ 2 := Smooth.square _
    have h2 : (𝔼 x, (qrt (f x)) ^ 2) ^ 2 ≤ 𝔼 x, ((qrt (f x)) ^ 2) ^ 2 := Smooth.square _
    have h3 : ((𝔼 x, qrt (f x)) ^ 2) ^ 2 ≤ (𝔼 x, (qrt (f x)) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h1 2
    have h4 : (𝔼 x, ((qrt (f x)) ^ 2) ^ 2) = 𝔼 x, f x :=
      Finset.expect_congr rfl fun x _ => by
        rw [← pow_mul, show 2 * 2 = 4 by rfl, qrt_pow_four (hf x)]
    linarith [show (𝔼 x, qrt (f x)) ^ 4 = ((𝔼 x, qrt (f x)) ^ 2) ^ 2 by ring]
  have := qrt_le_qrt hpow4
  rwa [qrt_pow_four_cancel hnn] at this

private theorem maxB_eq (a b : ℕ) : maxB a b = max a b := by
  unfold maxB; by_cases h : a ≤ b
  · simp [Nat.ble_eq.mpr h, max_eq_right h]
  · have hb : Nat.ble a b = false := by
      cases h' : Nat.ble a b
      · rfl
      · exact absurd (Nat.ble_eq.mp h') h
    simp [hb, max_eq_left (by omega : b ≤ a)]

private theorem minB_eq (a b : ℕ) : minB a b = min a b := by
  unfold minB; by_cases h : a ≤ b
  · simp [Nat.ble_eq.mpr h, min_eq_left h]
  · have hb : Nat.ble a b = false := by
      cases h' : Nat.ble a b
      · rfl
      · exact absurd (Nat.ble_eq.mp h') h
    simp [hb, min_eq_right (by omega : b ≤ a)]

/-- Exact `Case 5` (`r = 2 + loop`) weight vector for fixed `rB, rC : Fin 262144` and `s : Fin 8`. -/
private def w5Exact (rB rC : Fin 262144) (s : Fin 8) : ℝ :=
  let i1 : ℕ := s.val % 2
  let i2 : ℕ := (s.val / 2) % 2
  let i3 : ℕ := (s.val / 4) % 2
  (𝔼 ry : Fin 262144,
    flag ((if 262144 ≤ ry.val + rB.val then 1 else 0) = i1 ∧
          (if 262144 ≤ ry.val + rC.val then 1 else 0) = i2 ∧
          (if 131072 ≤ ry.val then 1 else 0) = i3)) +
  flag (s.val = 0) * (87 / 1024 : ℝ) +
  flag (i3 = 1 ∧ (if 131072 ≤ rB.val then 1 else 0) = i1 ∧ (if 131072 ≤ rC.val then 1 else 0) = i2) * (87 / 1024 : ℝ) +
  flag (rB.val ≠ 0 ∧ rB.val ≠ 131072 ∧ i1 = 1 ∧
        (if rB.val ≤ rC.val then 1 else 0) = i2 ∧ (if rB.val < 131072 then 1 else 0) = i3) * (87 / 1024 : ℝ) +
  flag (rC.val ≠ 0 ∧ rC.val ≠ 131072 ∧ i2 = 1 ∧
        (if rC.val ≤ rB.val then 1 else 0) = i1 ∧ (if rC.val < 131072 then 1 else 0) = i3) * (87 / 1024 : ℝ)

private theorem w5Exact_nonneg (rB rC : Fin 262144) (s : Fin 8) : 0 ≤ w5Exact rB rC s := by
  unfold w5Exact
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_
  · exact Finset.expect_nonneg fun _ _ => flag_nonneg _
  · exact mul_nonneg (flag_nonneg _) (by norm_num)
  · exact mul_nonneg (flag_nonneg _) (by norm_num)
  · exact mul_nonneg (flag_nonneg _) (by norm_num)
  · exact mul_nonneg (flag_nonneg _) (by norm_num)

/-- Pointwise dominance of `w5Exact` by `intervalW1024Clean b0 b1 c0 c1 / 1024` on every box
`256 * b0 ≤ rB < 256 * b1`, `256 * c0 ≤ rC < 256 * c1`. -/
private theorem w5Exact_le_box (rB rC : Fin 262144) {b0 b1 c0 c1 : ℕ}
    (hb0 : 256 * b0 ≤ rB.val) (hb1 : rB.val < 256 * b1) (hb1_le : b1 ≤ 1024)
    (hc0 : 256 * c0 ≤ rC.val) (hc1 : rC.val < 256 * c1) (hc1_le : c1 ≤ 1024) (s : Fin 8) :
    w5Exact rB rC s ≤ ((o8Get (intervalW1024Clean b0 b1 c0 c1) s.val : ℕ) : ℝ) / 1024 := by
  set i1 : ℕ := s.val % 2
  set i2 : ℕ := (s.val / 2) % 2
  set i3 : ℕ := (s.val / 4) % 2
  have ho8 : o8Get (intervalW1024Clean b0 b1 c0 c1) s.val =
      (minB (512 * (i3 + 1)) (minB (cond (Nat.beq i1 1) 1024 (1024 - b0)) (cond (Nat.beq i2 1) 1024 (1024 - c0))) -
       maxB (512 * i3) (maxB ((1024 - b1) * i1) ((1024 - c1) * i2))) +
      (cond (Nat.beq s.val 0) 87 0) +
      (cond (Nat.beq i3 1)
        (let ok1 := (Nat.beq i1 0 && Nat.ble (b0 + 1) 512) || (Nat.beq i1 1 && Nat.ble 513 b1)
         let ok2 := (Nat.beq i2 0 && Nat.ble (c0 + 1) 512) || (Nat.beq i2 1 && Nat.ble 513 c1)
         cond (ok1 && ok2) 87 0) 0) +
      (cond (Nat.beq i1 1)
        (let ok2 := (Nat.beq i2 0 && Nat.ble (c0 + 1) b1) || (Nat.beq i2 1 && Nat.ble (b0 + 1) c1)
         let ok3 := (Nat.beq i3 0 && Nat.ble 513 b1) || (Nat.beq i3 1 && Nat.ble (b0 + 1) 512)
         cond (ok2 && ok3) 87 0) 0) +
      (cond (Nat.beq i2 1)
        (let ok1 := (Nat.beq i1 0 && Nat.ble (b0 + 1) c1) || (Nat.beq i1 1 && Nat.ble (c0 + 1) b1)
         let ok3 := (Nat.beq i3 0 && Nat.ble 513 c1) || (Nat.beq i3 1 && Nat.ble (c0 + 1) 512)
         cond (ok1 && ok3) 87 0) 0) := by
    fin_cases s <;> rfl
  rw [ho8]
  push_cast
  simp only [add_div]
  unfold w5Exact
  have hhi1 : i1 = 0 ∨ i1 = 1 := by omega
  have hhi2 : i2 = 0 ∨ i2 = 1 := by omega
  have hhi3 : i3 = 0 ∨ i3 = 1 := by omega
  refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_
  · -- Term 1: `ev0`
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    have hcard_eq : (∑ ry : Fin 262144,
        flag ((if 262144 ≤ ry.val + rB.val then 1 else 0) = i1 ∧
              (if 262144 ≤ ry.val + rC.val then 1 else 0) = i2 ∧
              (if 131072 ≤ ry.val then 1 else 0) = i3)) =
        ((Finset.univ.filter (fun ry : Fin 262144 =>
          (if 262144 ≤ ry.val + rB.val then 1 else 0) = i1 ∧
          (if 262144 ≤ ry.val + rC.val then 1 else 0) = i2 ∧
          (if 131072 ≤ ry.val then 1 else 0) = i3)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun ry _ => by unfold flag; split <;> simp
    rw [hcard_eq]
    set L := maxB (512 * i3) (maxB ((1024 - b1) * i1) ((1024 - c1) * i2))
    set R := minB (512 * (i3 + 1)) (minB (cond (Nat.beq i1 1) 1024 (1024 - b0)) (cond (Nat.beq i2 1) 1024 (1024 - c0)))
    have hL : L = max (512 * i3) (max ((1024 - b1) * i1) ((1024 - c1) * i2)) := by
      simp only [L, maxB_eq]
    have hR : R = min (512 * (i3 + 1)) (min (if i1 = 1 then 1024 else 1024 - b0) (if i2 = 1 then 1024 else 1024 - c0)) := by
      simp only [R, minB_eq]
      rcases hhi1 with h1 | h1 <;> rcases hhi2 with h2 | h2 <;> simp [h1, h2]
    have hsub : (Finset.univ.filter (fun ry : Fin 262144 =>
        (if 262144 ≤ ry.val + rB.val then 1 else 0) = i1 ∧
        (if 262144 ≤ ry.val + rC.val then 1 else 0) = i2 ∧
        (if 131072 ≤ ry.val then 1 else 0) = i3)).image Fin.val ⊆ Finset.Ico (256 * L) (256 * R) := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨ry, hry, rfl⟩
      rcases (Finset.mem_filter.mp hry).2 with ⟨h1, h2, h3⟩
      rw [Finset.mem_Ico, hL, hR]
      have hry_lt := ry.isLt
      have hB : 256 * ((1024 - b1) * i1) ≤ ry.val ∧ ry.val < 256 * (if i1 = 1 then 1024 else 1024 - b0) := by
        rcases hhi1 with hi | hi <;> simp only [hi, ↓reduceIte, zero_ne_one] at h1 ⊢
        · have : ry.val + rB.val < 262144 := by by_contra hc; simp [show 262144 ≤ ry.val + rB.val by omega] at h1
          omega
        · have : 262144 ≤ ry.val + rB.val := by by_contra hc; simp [hc] at h1
          omega
      have hC : 256 * ((1024 - c1) * i2) ≤ ry.val ∧ ry.val < 256 * (if i2 = 1 then 1024 else 1024 - c0) := by
        rcases hhi2 with hi | hi <;> simp only [hi, ↓reduceIte, zero_ne_one] at h2 ⊢
        · have : ry.val + rC.val < 262144 := by by_contra hc; simp [show 262144 ≤ ry.val + rC.val by omega] at h2
          omega
        · have : 262144 ≤ ry.val + rC.val := by by_contra hc; simp [hc] at h2
          omega
      have h3' : 256 * (512 * i3) ≤ ry.val ∧ ry.val < 256 * (512 * (i3 + 1)) := by
        rcases hhi3 with hi | hi <;> simp only [hi] at h3 ⊢
        · have : ry.val < 131072 := by by_contra hc; simp [show 131072 ≤ ry.val by omega] at h3
          omega
        · have : 131072 ≤ ry.val := by by_contra hc; simp [hc] at h3
          omega
      omega
    have hcard_le : (Finset.univ.filter (fun ry : Fin 262144 =>
        (if 262144 ≤ ry.val + rB.val then 1 else 0) = i1 ∧
        (if 262144 ≤ ry.val + rC.val then 1 else 0) = i2 ∧
        (if 131072 ≤ ry.val then 1 else 0) = i3)).card ≤ 256 * (R - L) := by
      have hinj := Finset.card_image_of_injective (Finset.univ.filter (fun ry : Fin 262144 =>
        (if 262144 ≤ ry.val + rB.val then 1 else 0) = i1 ∧
        (if 262144 ≤ ry.val + rC.val then 1 else 0) = i2 ∧
        (if 131072 ≤ ry.val then 1 else 0) = i3)) Fin.val_injective
      rw [← hinj]
      refine (Finset.card_le_card hsub).trans ?_
      rw [Nat.card_Ico]; omega
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    have hcast : ((Finset.univ.filter (fun ry : Fin 262144 =>
        (if 262144 ≤ ry.val + rB.val then 1 else 0) = i1 ∧
        (if 262144 ≤ ry.val + rC.val then 1 else 0) = i2 ∧
        (if 131072 ≤ ry.val then 1 else 0) = i3)).card : ℝ) ≤ (256 * (R - L) : ℕ) :=
      Nat.cast_le.mpr hcard_le
    push_cast at hcast ⊢
    linarith
  · -- Term 2: `s = 0`
    by_cases hs0 : s.val = 0
    · simp [flag, hs0]
    · have hb : Nat.beq s.val 0 = false := by cases h : Nat.beq s.val 0 <;> simp_all
      simp [flag, hs0, hb]
  · -- Term 3: `j0 = 2`, `ry ∈ [108800, 131072)`
    by_cases hcond : i3 = 1 ∧ (if 131072 ≤ rB.val then 1 else 0) = i1 ∧ (if 131072 ≤ rC.val then 1 else 0) = i2
    · rw [flag_true hcond, one_mul]
      have hok1 : ((Nat.beq i1 0 && Nat.ble (b0 + 1) 512) || (Nat.beq i1 1 && Nat.ble 513 b1)) = true := by
        rcases hhi1 with hi | hi
        · have : rB.val < 131072 := by by_contra hc; simp [show 131072 ≤ rB.val by omega, hi] at hcond
          simp [hi, Nat.ble_eq.mpr (by omega : b0 + 1 ≤ 512)]
        · have : 131072 ≤ rB.val := by by_contra hc; simp [hc, hi] at hcond
          simp [hi, Nat.ble_eq.mpr (by omega : 513 ≤ b1)]
      have hok2 : ((Nat.beq i2 0 && Nat.ble (c0 + 1) 512) || (Nat.beq i2 1 && Nat.ble 513 c1)) = true := by
        rcases hhi2 with hi | hi
        · have : rC.val < 131072 := by by_contra hc; simp [show 131072 ≤ rC.val by omega, hi] at hcond
          simp [hi, Nat.ble_eq.mpr (by omega : c0 + 1 ≤ 512)]
        · have : 131072 ≤ rC.val := by by_contra hc; simp [hc, hi] at hcond
          simp [hi, Nat.ble_eq.mpr (by omega : 513 ≤ c1)]
      simp [hcond.1, hok1, hok2]
    · rw [flag_false hcond, zero_mul]; positivity
  · -- Term 4: `j0 = 0`, `rB ≠ 0, 131072`
    by_cases hcond : rB.val ≠ 0 ∧ rB.val ≠ 131072 ∧ i1 = 1 ∧
        (if rB.val ≤ rC.val then 1 else 0) = i2 ∧ (if rB.val < 131072 then 1 else 0) = i3
    · rw [flag_true hcond, one_mul]
      have hok2 : ((Nat.beq i2 0 && Nat.ble (c0 + 1) b1) || (Nat.beq i2 1 && Nat.ble (b0 + 1) c1)) = true := by
        rcases hhi2 with hi | hi
        · have : rC.val < rB.val := by by_contra hc; simp [show rB.val ≤ rC.val by omega, hi] at hcond
          simp [hi, Nat.ble_eq.mpr (by omega : c0 + 1 ≤ b1)]
        · have : rB.val ≤ rC.val := by by_contra hc; simp [hc, hi] at hcond
          simp [hi, Nat.ble_eq.mpr (by omega : b0 + 1 ≤ c1)]
      have hok3 : ((Nat.beq i3 0 && Nat.ble 513 b1) || (Nat.beq i3 1 && Nat.ble (b0 + 1) 512)) = true := by
        rcases hhi3 with hi | hi
        · have : 131072 < rB.val := by by_contra hc; simp [show rB.val < 131072 by omega, hi] at hcond
          simp [hi, Nat.ble_eq.mpr (by omega : 513 ≤ b1)]
        · have : rB.val < 131072 := by by_contra hc; simp [hc, hi] at hcond
          simp [hi, Nat.ble_eq.mpr (by omega : b0 + 1 ≤ 512)]
      simp [hcond.2.2.1, hok2, hok3]
    · rw [flag_false hcond, zero_mul]; positivity
  · -- Term 5: `j0 = 1`, `rC ≠ 0, 131072`
    by_cases hcond : rC.val ≠ 0 ∧ rC.val ≠ 131072 ∧ i2 = 1 ∧
        (if rC.val ≤ rB.val then 1 else 0) = i1 ∧ (if rC.val < 131072 then 1 else 0) = i3
    · rw [flag_true hcond, one_mul]
      have hok1 : ((Nat.beq i1 0 && Nat.ble (b0 + 1) c1) || (Nat.beq i1 1 && Nat.ble (c0 + 1) b1)) = true := by
        rcases hhi1 with hi | hi
        · have : rB.val < rC.val := by by_contra hc; simp [show rC.val ≤ rB.val by omega, hi] at hcond
          simp [hi, Nat.ble_eq.mpr (by omega : b0 + 1 ≤ c1)]
        · have : rC.val ≤ rB.val := by by_contra hc; simp [hc, hi] at hcond
          simp [hi, Nat.ble_eq.mpr (by omega : c0 + 1 ≤ b1)]
      have hok3 : ((Nat.beq i3 0 && Nat.ble 513 c1) || (Nat.beq i3 1 && Nat.ble (c0 + 1) 512)) = true := by
        rcases hhi3 with hi | hi
        · have : 131072 < rC.val := by by_contra hc; simp [show rC.val < 131072 by omega, hi] at hcond
          simp [hi, Nat.ble_eq.mpr (by omega : 513 ≤ c1)]
        · have : rC.val < 131072 := by by_contra hc; simp [hc, hi] at hcond
          simp [hi, Nat.ble_eq.mpr (by omega : c0 + 1 ≤ 512)]
      simp [hcond.2.2.1, hok1, hok3]
    · rw [flag_false hcond, zero_mul]; positivity

private theorem sum_range_getElem (l : List ℕ) :
    (∑ k ∈ Finset.range l.length, if h : k < l.length then l[k] else 0) = l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.sum_cons]
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero, add_comm]
    congr 1
    rw [← ih]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkl : k < xs.length := Finset.mem_range.mp hk
    have hkl' : k + 1 < xs.length + 1 := Nat.succ_lt_succ hkl
    simp only [hkl', hkl, ↓reduceDIte]; rfl

private theorem carry_top (ry r : ℕ) (hry : ry < 262144) (hr : r < 262144) (hlo : 239872 ≤ ry) :
    (if 262144 ≤ ry + r then (1 : Fin 16384) else 0) +
      (if 262144 - (ry + r) % 262144 ≤ 131072 - ry % 131072 then 1 else 0) = 1 := by
  split_ifs <;> first | decide | omega

private theorem carry_mid (ry r : ℕ) (hry : ry < 131072) (hr : r < 262144) (hlo : 108800 ≤ ry) :
    (if 262144 ≤ ry + r then (1 : Fin 16384) else 0) +
      (if 262144 - (ry + r) % 262144 ≤ 131072 - ry % 131072 then 1 else 0) =
      if 131072 ≤ r then 1 else 0 := by
  split_ifs <;> first | decide | omega

private theorem carry_ev_self (ry r : ℕ) (_hry : ry < 262144) (_hr : r < 262144) :
    (if 262144 ≤ ry + r then (1 : Fin 16384) else 0) +
      (if 262144 - (ry + r) % 262144 ≤ 262144 - (ry + r) % 262144 then 1 else 0) =
      (if ry + r < 262144 then 0 else 1) + 1 := by
  split_ifs <;> first | decide | omega

private theorem carry_ev_other (ry r1 r2 : ℕ) (hry : ry < 262144) (hr1 : r1 < 262144) (hr2 : r2 < 262144)
    (_h1 : 262144 - (ry + r1) % 262144 < 22272) (hpos : r1 ≠ 0) :
    (if 262144 ≤ ry + r2 then (1 : Fin 16384) else 0) +
      (if 262144 - (ry + r2) % 262144 ≤ 262144 - (ry + r1) % 262144 then 1 else 0) =
      (if ry + r1 < 262144 then 0 else 1) + (if r1 ≤ r2 then 1 else 0) := by
  split_ifs <;> first | decide | omega

private theorem carry_ev_loop_c5 (ry r1 : ℕ) (hry : ry < 262144) (hr1 : r1 < 262144)
    (h1 : 262144 - (ry + r1) % 262144 < 22272) (h0 : r1 ≠ 0) (h131 : r1 ≠ 131072) :
    (if 131072 ≤ ry then (1 : Fin 16384) else 0) +
      (if 131072 - ry % 131072 ≤ 262144 - (ry + r1) % 262144 then 1 else 0) =
      2 * (if ry + r1 < 262144 then 0 else 1) + (if r1 < 131072 then 1 else 0) := by
  split_ifs <;> first | decide | omega

private theorem carry_ev_loop_r3 (ry r1 : ℕ) (hry : ry < 262144) (hr1 : r1 < 262144)
    (h1 : 262144 - (ry + r1) % 262144 < 22272) (h0 : r1 ≠ 0) :
    (if 131072 ≤ ry then (1 : Fin 16384) else 0) +
      (if 131072 - ry % 131072 ≤ 262144 - (ry + r1) % 262144 then 1 else 0) =
      2 * (if ry + r1 < 262144 then 0 else 1) + (if r1 ≤ 131072 then 1 else 0) := by
  split_ifs <;> first | decide | omega

private theorem carry_top0 (ry r : ℕ) (hry : ry < 262144) (hr : r < 262144) (hlo : 239872 ≤ ry) :
    (if 262144 ≤ ry + r then (1 : Fin 16384) else 0) +
      (if 262144 - (ry + r) % 262144 ≤ 262144 - (ry + 0) % 262144 then 1 else 0) = 1 := by
  split_ifs <;> first | decide | omega

private theorem carry_top0_loop (ry : ℕ) (hry : ry < 262144) (hlo : 239872 ≤ ry) :
    (if 131072 ≤ ry then (1 : Fin 16384) else 0) +
      (if 131072 - ry % 131072 ≤ 262144 - (ry + 0) % 262144 then 1 else 0) = 2 := by
  split_ifs <;> first | decide | omega

private theorem checkCol32_extract (ic : Fin 32) :
    ∃ r : Fin 32 → ℕ,
      (∀ ib : Fin 32,
        let yLo := ib.val * 32; let yHi := yLo + 32
        let cLo := ic.val * 32; let cHi := cLo + 32
        (if yHi + 87 ≤ 1024 then evalBoxClean litStMv6 yLo (yHi + 87) cLo cHi
         else evalBoxClean litStMv6 yLo 1024 cLo cHi + evalBoxClean litStMv6 0 (yHi + 87 - 1024) cLo cHi) ≤
          r ib ^ 4 * 2 ^ 72) ∧
      (∑ ib : Fin 32, r ib) ≤ 4812 := by
  have hall := ok_grid_cols
  have hcol_aux : ∀ (cols : List (List ℕ)) (ic0 : ℕ),
      checkAllCols32.go litStMv6 litPow72 ic0 cols = true →
      ic0 ≤ ic.val → ic.val < ic0 + cols.length →
      ∃ col : List ℕ, checkCol32 litStMv6 litPow72 ic.val col = true := by
    intro cols
    induction cols with
    | nil => intro ic0 _ h1 h2; simp at h2; omega
    | cons c tl ih =>
      intro ic0 hgo h1 h2
      simp only [checkAllCols32.go, Bool.and_eq_true] at hgo
      by_cases heq : ic.val = ic0
      · exact ⟨c, heq ▸ hgo.1⟩
      · exact ih (ic0 + 1) hgo.2 (by omega) (by simp at h2; omega)
  have hlen : rGrid32Cols.length = 32 := by decide
  obtain ⟨col, hcol⟩ := hcol_aux rGrid32Cols 0 hall (Nat.zero_le _) (by omega)
  have hloop : ∀ (rem : List ℕ) (ib0 sum0 : ℕ),
      checkCol32.loop litStMv6 litPow72 (ic.val * 32) (ic.val * 32 + 32) ib0 rem sum0 = true →
      ib0 + rem.length = 32 ∧ sum0 + rem.sum ≤ 4812 ∧
      ∀ k : ℕ, (hk : k < rem.length) →
        let ib := ib0 + k
        let yLo := ib * 32; let yHi := yLo + 32
        (if yHi + 87 ≤ 1024 then evalBoxClean litStMv6 yLo (yHi + 87) (ic.val * 32) (ic.val * 32 + 32)
         else evalBoxClean litStMv6 yLo 1024 (ic.val * 32) (ic.val * 32 + 32) +
              evalBoxClean litStMv6 0 (yHi + 87 - 1024) (ic.val * 32) (ic.val * 32 + 32)) ≤
          rem[k] ^ 4 * 2 ^ 72 := by
    intro rem
    induction rem with
    | nil =>
      intro ib0 sum0 h
      simp only [checkCol32.loop, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
      exact ⟨by simp [h.1], by simp [h.2], fun k hk => by simp at hk⟩
    | cons rv tl ih =>
      intro ib0 sum0 h
      simp only [checkCol32.loop, Bool.and_eq_true, Nat.ble_eq] at h
      obtain ⟨hlen', hsum', hval'⟩ := ih (ib0 + 1) (sum0 + rv) h.2
      refine ⟨by simp; omega, by simp; omega, fun k hk => ?_⟩
      cases k with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero]
        have h1 := h.1
        rw [litPow72_eq] at h1
        have hpow : rv * rv * rv * rv = rv ^ 4 := by ring
        rw [hpow] at h1
        by_cases hle : ib0 * 32 + 32 + 87 ≤ 1024
        · simp only [hle, ↓reduceIte]
          simpa [Nat.ble_eq.mpr hle] using h1
        · simp only [hle, ↓reduceIte]
          have hbf : Nat.ble (ib0 * 32 + 32 + 87) 1024 = false := by
            cases h' : Nat.ble (ib0 * 32 + 32 + 87) 1024
            · rfl
            · exact absurd (Nat.ble_eq.mp h') hle
          simpa [hbf] using h1
      | succ k' =>
        simp only [List.getElem_cons_succ, show ib0 + (k' + 1) = ib0 + 1 + k' by omega]
        exact hval' k' (by simp at hk; omega)
  obtain ⟨hclen, hcsum, hcval⟩ := hloop col 0 0 hcol
  simp only [Nat.zero_add] at hclen hcsum hcval
  refine ⟨fun ib => col[ib.val]'(by omega), fun ib => hcval ib.val (by omega), ?_⟩
  have hsum_eq : (∑ ib : Fin 32, col[ib.val]'(by omega)) = col.sum := by
    have hcon : (∑ ib : Fin 32, col[ib.val]'(by omega)) =
        ∑ ib : Fin 32, if h : ib.val < col.length then col[ib.val] else 0 :=
      Finset.sum_congr rfl fun ib _ => by
        have hlt : ib.val < col.length := by omega
        simp [hlt]
    rw [hcon, Fin.sum_univ_eq_sum_range (fun k => if h : k < col.length then col[k] else 0), ← hclen]
    exact sum_range_getElem col
  rw [hsum_eq]
  exact hcsum

set_option maxHeartbeats 800000 in
/-- Case 5 (`r = 2 + loop`): `s = {(a, b), (a, c), (a, a)}` with `c < b < a`. -/
theorem branch_case5 {ρ : Type} [Fintype ρ] [Nonempty ρ]
    (v : Exposure.Trace ρ) (a b c : ℕ) (hba : b < a) (hcb : c < b) (w : Finset Op)
    (hw : orderedEdges w) (he : ∀ p ∈ w, p.1 < a)
    (ha : Seam.ready v a) (hb : Seam.ready v b) :
    (𝔼 R, 𝔼 z, flag (v.ok R z a ∧
      edgesum {(a, b), (a, c), (a, a)} (v.get R z) ∈ Grouped.targets w (v.get R z))) ≤
      2 ^ 20 * Real.sqrt ((qrt (1 / 2)) ^ (5516 - w.card) * (235 / 100 : ℝ) ^ 394) := by
  have hab : (a, b) ≠ (a, c) := fun h => by have := congrArg Prod.snd h; omega
  have haa1 : (a, b) ≠ (a, a) := fun h => by have := congrArg Prod.snd h; omega
  have haa2 : (a, c) ≠ (a, a) := fun h => by have := congrArg Prod.snd h; omega
  let P : RingTape → ρ → Space → Prop := fun R z xa =>
    label xa (v.get R z b) + label xa (v.get R z c) + label xa xa ∈ Grouped.targets w (v.get R z)
  let cov (xb xc : Space) (i : Suffix) (ya : Word) (z0 : Fin 7 × Bool → ZMod 2) : Prop :=
    let uy := qHalf ya; let ry := (rHalf ya).val
    let qB := qHalf (xb i); let rB := (rHalf (xb i)).val
    let qC := qHalf (xc i); let rC := (rHalf (xc i)).val
    let s0 : Fin 8 := ⟨(if 262144 ≤ ry + rB then 1 else 0) +
      2 * (if 262144 ≤ ry + rC then 1 else 0) + 4 * (if 131072 ≤ ry then 1 else 0), by split_ifs <;> omega⟩
    (z0 = tag5Fin qB qC uy s0) ∨
    (239872 ≤ ry ∧ z0 = tag5Fin qB qC (uy + 1) 0) ∨
    (108800 ≤ ry ∧ ry < 131072 ∧
      let s2 : Fin 8 := ⟨(if 131072 ≤ rB then 1 else 0) + 2 * (if 131072 ≤ rC then 1 else 0) + 4, by split_ifs <;> omega⟩
      z0 = tag5Fin qB qC uy s2) ∨
    (rB ≠ 0 ∧ rB ≠ 131072 ∧ 239872 ≤ (ry + rB) % 262144 ∧
      let sft : Fin 16384 := if ry + rB < 262144 then 0 else 1
      let sB : Fin 8 := ⟨1 + 2 * (if rB ≤ rC then 1 else 0) + 4 * (if rB < 131072 then 1 else 0), by split_ifs <;> omega⟩
      z0 = tag5Fin qB qC (uy + sft) sB) ∨
    (rC ≠ 0 ∧ rC ≠ 131072 ∧ 239872 ≤ (ry + rC) % 262144 ∧
      let sft : Fin 16384 := if ry + rC < 262144 then 0 else 1
      let sC : Fin 8 := ⟨(if rC ≤ rB then 1 else 0) + 2 + 4 * (if rC < 131072 then 1 else 0), by split_ifs <;> omega⟩
      z0 = tag5Fin qB qC (uy + sft) sC)
  let Q : RingTape → ρ → Space → Prop := fun R z ya =>
    ∃ m ∈ Grouped.targets w (v.get R z), ∀ i : Suffix, cov (v.get R z b) (v.get R z c) i (ya i) (flatMarks m i)
  let Zword (xb xc : Word) : ℝ :=
    ∑ a0 : Fin 8, ∑ b0 : Fin 8, ∑ c0 : Fin 8, ∑ d0 : Fin 8,
      w5Exact (rHalf xb) (rHalf xc) a0 * w5Exact (rHalf xb) (rHalf xc) b0 *
      w5Exact (rHalf xb) (rHalf xc) c0 * w5Exact (rHalf xb) (rHalf xc) d0 *
      C5Fixed (qHalf xb) (qHalf xc) a0 b0 c0 d0
  let Zbox (qB qC : Fin 16384) (b0 b1 c0 c1 : ℕ) : ℝ :=
    ∑ sa : Fin 8, ∑ sb : Fin 8, ∑ sc : Fin 8, ∑ sd : Fin 8,
      (((o8Get (intervalW1024Clean b0 b1 c0 c1) sa.val : ℕ) : ℝ) / 1024) *
      (((o8Get (intervalW1024Clean b0 b1 c0 c1) sb.val : ℕ) : ℝ) / 1024) *
      (((o8Get (intervalW1024Clean b0 b1 c0 c1) sc.val : ℕ) : ℝ) / 1024) *
      (((o8Get (intervalW1024Clean b0 b1 c0 c1) sd.val : ℕ) : ℝ) / 1024) *
      C5Fixed qB qC sa sb sc sd
  let Zwid (yb xc : Word) : ℝ :=
    let qB' := qHalf yb
    let ib := (rHalf yb).val / 8192
    let ic := (rHalf xc).val / 8192
    let yLo := ib * 32; let yHi := yLo + 32
    let cLo := ic * 32; let cHi := cLo + 32
    if yHi + 87 ≤ 1024 then Zbox qB' (qHalf xc) yLo (yHi + 87) cLo cHi
    else Zbox qB' (qHalf xc) yLo 1024 cLo cHi + Zbox (qB' + 1) (qHalf xc) 0 (yHi + 87 - 1024) cLo cHi
  let Ψ : RingTape → ρ → Space → ℝ := fun R z xb => ∏ i : Suffix, qrt (Zword (xb i) (v.get R z c i))
  let Ψwid : RingTape → ρ → Space → ℝ := fun R z yb => ∏ i : Suffix, qrt (Zwid (yb i) (v.get R z c i))
  have hZbox_nn : ∀ qB qC b0 b1 c0 c1, 0 ≤ Zbox qB qC b0 b1 c0 c1 := fun qB qC b0 b1 c0 c1 =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (by positivity)) (by positivity)) (by positivity)) (C5Fixed_nonneg _ _ _ _ _ _)
  have hZword_nn : ∀ xb xc, 0 ≤ Zword xb xc := fun xb xc =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (w5Exact_nonneg _ _ _) (w5Exact_nonneg _ _ _)) (w5Exact_nonneg _ _ _))
        (w5Exact_nonneg _ _ _)) (C5Fixed_nonneg _ _ _ _ _ _)
  have hrew : ∀ R z,
      flag (v.ok R z a ∧ edgesum {(a, b), (a, c), (a, a)} (v.get R z) ∈ Grouped.targets w (v.get R z)) =
      flag (v.ok R z a ∧ P R z (v.get R z a)) := fun R z => by
    have hsum : edgesum {(a, b), (a, c), (a, a)} (v.get R z) =
        label (v.get R z a) (v.get R z b) + label (v.get R z a) (v.get R z c) +
          label (v.get R z a) (v.get R z a) := by
      unfold edgesum
      rw [Finset.sum_insert (by simp [hab, haa1]), Finset.sum_insert (by simp [haa2]),
          Finset.sum_singleton, add_assoc]
    simp only [P, hsum]
  simp_rw [hrew]
  refine blur_cs_double_gen v a b hba ha hb P Q ?_ ?_ Ψ Ψwid
    (fun _ _ _ => Finset.prod_nonneg fun _ _ => qrt_nonneg _)
    (fun _ _ _ => Finset.prod_nonneg fun _ _ => qrt_nonneg _)
    (fun R z z' xb hlt => by simp only [Ψ, hlt c hcb]) ?_
    (pow_nonneg (qrt_nonneg _) _) (by positivity) ?_ ?_
  · -- `hmeas`
    intro R z z' xa hlt hp
    unfold P at hp ⊢
    rw [← Grouped.same w a hw he _ _ hlt, ← hlt b hba, ← hlt c (lt_trans hcb hba)]
    exact hp
  · -- `hwid`: `P R z xa → ∀ d, Q R z (xa + widen d)`
    intro R z xa hp d
    refine ⟨label xa (v.get R z b) + label xa (v.get R z c) + label xa xa, hp, fun i => ?_⟩
    set ya := xa + widen d
    set δ := (d i).val
    have hδ : δ < 22272 := (d i).isLt
    set uy := qHalf (ya i); set ry := (rHalf (ya i)).val
    set qB := qHalf (v.get R z b i); set rB := (rHalf (v.get R z b i)).val
    set qC := qHalf (v.get R z c i); set rC := (rHalf (v.get R z c i)).val
    have hry : ry < 262144 := (rHalf (ya i)).isLt
    have hrB : rB < 262144 := (rHalf (v.get R z b i)).isLt
    have hrC : rC < 262144 := (rHalf (v.get R z c i)).isLt
    have hflat : flatMarks (label xa (v.get R z b) + label xa (v.get R z c) + label xa xa) i =
        fun p =>
          wordTag (qWord (Rectangle.pair ya (v.get R z b) i + δ)) p.1 p.2 +
          wordTag (qWord (Rectangle.pair ya (v.get R z c) i + δ)) p.1 p.2 +
          wordTag (qWord (Rectangle.pair ya ya i + (2 * δ : ℕ))) p.1 p.2 := by
      funext p
      change Rectangle.tag (Rectangle.pair xa (v.get R z b) i) p.1 p.2 +
             Rectangle.tag (Rectangle.pair xa (v.get R z c) i) p.1 p.2 +
             Rectangle.tag (Rectangle.pair xa xa i) p.1 p.2 = _
      rw [tag_congr (pair_sub_widen xa (v.get R z b) d i),
          tag_congr (pair_sub_widen xa (v.get R z c) d i),
          tag_congr (pair_loop_sub_widen xa d i),
          tag_eq_wordTag, tag_eq_wordTag, tag_eq_wordTag]
      push_cast; rfl
    rw [hflat]
    have hqr1 := pair_qr_from_half (ya i) (v.get R z b i)
    have hqr2 := pair_qr_from_half (ya i) (v.get R z c i)
    have hqr3 := pair_loop_qr_from_half (ya i)
    set T0 : ℕ := 262144 - (ry + rB) % 262144
    set T1 : ℕ := 262144 - (ry + rC) % 262144
    set T2 : ℕ := 131072 - ry % 131072
    have hq1 : ∀ t : ℕ, t < 22272 →
        qWord (Rectangle.pair ya (v.get R z b) i + t) =
          uy + qB + (if 262144 ≤ ry + rB then 1 else 0) + (if T0 ≤ t then 1 else 0) := fun t ht => by
      rw [qWord_add_small_eq' _ (by omega)]
      simp only [Rectangle.pair, hqr1.1, hqr1.2, T0, uy, ry, qB, rB]
    have hq2 : ∀ t : ℕ, t < 22272 →
        qWord (Rectangle.pair ya (v.get R z c) i + t) =
          uy + qC + (if 262144 ≤ ry + rC then 1 else 0) + (if T1 ≤ t then 1 else 0) := fun t ht => by
      rw [qWord_add_small_eq' _ (by omega)]
      simp only [Rectangle.pair, hqr2.1, hqr2.2, T1, uy, ry, qC, rC]
    have hq3 : ∀ t : ℕ, t < 22272 →
        qWord (Rectangle.pair ya ya i + (2 * t : ℕ)) =
          2 * uy + (if 131072 ≤ ry then 1 else 0) + (if T2 ≤ t then 1 else 0) := fun t ht => by
      rw [qWord_add_small_eq' _ (by omega)]
      simp only [Rectangle.pair, hqr3.1, hqr3.2, uy, ry]
      have hiff : (262144 - (2 * (rHalf (ya i)).val) % 262144 ≤ 2 * t) ↔ (T2 ≤ t) := by dsimp only [T2, ry]; omega
      simp only [hiff]
    let T : Fin 3 → ℕ := ![T0, T1, T2]
    rcases monotone_jump_cover T hδ with hno | ⟨j0, hTj0, hiff⟩
    · -- No jump: `ev0`
      left
      have h0 : ¬(T0 ≤ δ) := by have := hno 0; change δ < T0 at this; omega
      have h1 : ¬(T1 ≤ δ) := by have := hno 1; change δ < T1 at this; omega
      have h2 : ¬(T2 ≤ δ) := by have := hno 2; change δ < T2 at this; omega
      rw [hq1 δ hδ, hq2 δ hδ, hq3 δ hδ]
      simp only [h0, h1, h2, ↓reduceIte, add_zero]
      change _ = tag5Fin qB qC uy ⟨(if 262144 ≤ ry + rB then 1 else 0) +
        2 * (if 262144 ≤ ry + rC then 1 else 0) + 4 * (if 131072 ≤ ry then 1 else 0), _⟩
      unfold tag5Fin
      funext p
      have hs0_0 : ((if 262144 ≤ ry + rB then 1 else 0) +
          2 * (if 262144 ≤ ry + rC then 1 else 0) + 4 * (if 131072 ≤ ry then 1 else 0)) % 2 =
          if 262144 ≤ ry + rB then 1 else 0 := by split_ifs <;> omega
      have hs0_1 : (((if 262144 ≤ ry + rB then 1 else 0) +
          2 * (if 262144 ≤ ry + rC then 1 else 0) + 4 * (if 131072 ≤ ry then 1 else 0)) / 2) % 2 =
          if 262144 ≤ ry + rC then 1 else 0 := by split_ifs <;> omega
      have hs0_2 : (((if 262144 ≤ ry + rB then 1 else 0) +
          2 * (if 262144 ≤ ry + rC then 1 else 0) + 4 * (if 131072 ≤ ry then 1 else 0)) / 4) % 2 =
          if 131072 ≤ ry then 1 else 0 := by split_ifs <;> omega
      have hfin0 : (⟨if 262144 ≤ ry + rB then 1 else 0, by split_ifs <;> omega⟩ : Fin 16384) =
          if 262144 ≤ ry + rB then 1 else 0 := by split_ifs <;> rfl
      have hfin1 : (⟨if 262144 ≤ ry + rC then 1 else 0, by split_ifs <;> omega⟩ : Fin 16384) =
          if 262144 ≤ ry + rC then 1 else 0 := by split_ifs <;> rfl
      have hfin2 : (⟨if 131072 ≤ ry then 1 else 0, by split_ifs <;> omega⟩ : Fin 16384) =
          if 131072 ≤ ry then 1 else 0 := by split_ifs <;> rfl
      simp only [hs0_0, hs0_1, hs0_2, hfin0, hfin1, hfin2]
    · -- Jump at `j0`: first rewrite all 3 `qWord` terms at `t := T j0`
      have hjump_eq :
          (fun p : Fin 7 × Bool =>
            wordTag (qWord (Rectangle.pair ya (v.get R z b) i + δ)) p.1 p.2 +
            wordTag (qWord (Rectangle.pair ya (v.get R z c) i + δ)) p.1 p.2 +
            wordTag (qWord (Rectangle.pair ya ya i + (2 * δ : ℕ))) p.1 p.2) =
          fun p =>
            wordTag (uy + qB + (if 262144 ≤ ry + rB then 1 else 0) + (if T0 ≤ T j0 then 1 else 0)) p.1 p.2 +
            wordTag (uy + qC + (if 262144 ≤ ry + rC then 1 else 0) + (if T1 ≤ T j0 then 1 else 0)) p.1 p.2 +
            wordTag (2 * uy + (if 131072 ≤ ry then 1 else 0) + (if T2 ≤ T j0 then 1 else 0)) p.1 p.2 := by
        rw [hq1 δ hδ, hq2 δ hδ, hq3 δ hδ]
        have h0 : (T0 ≤ δ) ↔ (T0 ≤ T j0) := hiff 0
        have h1 : (T1 ≤ δ) ↔ (T1 ≤ T j0) := hiff 1
        have h2 : (T2 ≤ δ) ↔ (T2 ≤ T j0) := hiff 2
        simp only [h0, h1, h2]
      rw [hjump_eq]
      have hcongr3 : ∀ (p : Fin 7 × Bool) (a1 a2 b1 b2 c1 c2 : Fin 16384),
          a1 = a2 → b1 = b2 → c1 = c2 →
          wordTag a1 p.1 p.2 + wordTag b1 p.1 p.2 + wordTag c1 p.1 p.2 =
          wordTag a2 p.1 p.2 + wordTag b2 p.1 p.2 + wordTag c2 p.1 p.2 := fun _ _ _ _ _ _ _ h1 h2 h3 => by
        rw [h1, h2, h3]
      -- Helper for the `j0 = 2` (`T2 < 22272`) branch
      have hbranch2 : T2 < 22272 → T j0 = T2 →
          (239872 ≤ ry ∧
            (fun p : Fin 7 × Bool =>
              wordTag (uy + qB + (if 262144 ≤ ry + rB then 1 else 0) + (if T0 ≤ T j0 then 1 else 0)) p.1 p.2 +
              wordTag (uy + qC + (if 262144 ≤ ry + rC then 1 else 0) + (if T1 ≤ T j0 then 1 else 0)) p.1 p.2 +
              wordTag (2 * uy + (if 131072 ≤ ry then 1 else 0) + (if T2 ≤ T j0 then 1 else 0)) p.1 p.2) =
            tag5Fin qB qC (uy + 1) 0) ∨
          (108800 ≤ ry ∧ ry < 131072 ∧
            let s2 : Fin 8 := ⟨(if 131072 ≤ rB then 1 else 0) + 2 * (if 131072 ≤ rC then 1 else 0) + 4, by split_ifs <;> omega⟩
            (fun p : Fin 7 × Bool =>
              wordTag (uy + qB + (if 262144 ≤ ry + rB then 1 else 0) + (if T0 ≤ T j0 then 1 else 0)) p.1 p.2 +
              wordTag (uy + qC + (if 262144 ≤ ry + rC then 1 else 0) + (if T1 ≤ T j0 then 1 else 0)) p.1 p.2 +
              wordTag (2 * uy + (if 131072 ≤ ry then 1 else 0) + (if T2 ≤ T j0 then 1 else 0)) p.1 p.2) =
            tag5Fin qB qC uy s2) := by
        intro hT2 hjeq
        rw [hjeq]
        by_cases hhi : 131072 ≤ ry
        · left
          have hry2 : 239872 ≤ ry := by dsimp only [T2] at hT2; omega
          refine ⟨hry2, ?_⟩
          have hc1 : (if 262144 ≤ ry + rB then (1 : Fin 16384) else 0) + (if T0 ≤ T2 then 1 else 0) = 1 :=
            carry_top ry rB hry hrB hry2
          have hc2 : (if 262144 ≤ ry + rC then (1 : Fin 16384) else 0) + (if T1 ≤ T2 then 1 else 0) = 1 :=
            carry_top ry rC hry hrC hry2
          have hc3 : (if 131072 ≤ ry then (1 : Fin 16384) else 0) + (if T2 ≤ T2 then 1 else 0) = 2 := by
            simp only [hhi, le_rfl, ↓reduceIte]; rfl
          unfold tag5Fin; funext p
          simp only [Fin.val_zero, Nat.zero_mod, Nat.zero_div,
            show (⟨0, by decide⟩ : Fin 16384) = 0 from rfl, add_zero]
          rw [add_assoc (uy + qB), hc1, add_assoc (uy + qC), hc2, add_assoc (2 * uy), hc3]
          exact hcongr3 p _ _ _ _ _ _ (by ring) (by ring) (by ring)
        · right
          have hry1 : 108800 ≤ ry ∧ ry < 131072 := by dsimp only [T2] at hT2; omega
          refine ⟨hry1.1, hry1.2, ?_⟩
          have hc1 : (if 262144 ≤ ry + rB then (1 : Fin 16384) else 0) + (if T0 ≤ T2 then 1 else 0) =
              if 131072 ≤ rB then 1 else 0 := carry_mid ry rB hry1.2 hrB hry1.1
          have hc2 : (if 262144 ≤ ry + rC then (1 : Fin 16384) else 0) + (if T1 ≤ T2 then 1 else 0) =
              if 131072 ≤ rC then 1 else 0 := carry_mid ry rC hry1.2 hrC hry1.1
          have hc3 : (if 131072 ≤ ry then (1 : Fin 16384) else 0) + (if T2 ≤ T2 then 1 else 0) = 1 := by
            simp only [hhi, le_rfl, ↓reduceIte, zero_add]
          unfold tag5Fin; funext p
          have hb0 : ((if 131072 ≤ rB then 1 else 0) + 2 * (if 131072 ≤ rC then 1 else 0) + 4) % 2 =
              if 131072 ≤ rB then 1 else 0 := by split_ifs <;> omega
          have hb1 : (((if 131072 ≤ rB then 1 else 0) + 2 * (if 131072 ≤ rC then 1 else 0) + 4) / 2) % 2 =
              if 131072 ≤ rC then 1 else 0 := by split_ifs <;> omega
          have hb2 : (((if 131072 ≤ rB then 1 else 0) + 2 * (if 131072 ≤ rC then 1 else 0) + 4) / 4) % 2 = 1 := by
            split_ifs <;> omega
          have hfin1 : (⟨if 131072 ≤ rB then 1 else 0, by split_ifs <;> omega⟩ : Fin 16384) =
              if 131072 ≤ rB then 1 else 0 := by split_ifs <;> rfl
          have hfin2 : (⟨if 131072 ≤ rC then 1 else 0, by split_ifs <;> omega⟩ : Fin 16384) =
              if 131072 ≤ rC then 1 else 0 := by split_ifs <;> rfl
          rw [add_assoc (uy + qB), hc1, add_assoc (uy + qC), hc2, add_assoc (2 * uy), hc3]
          simp only [hb0, hb1, hb2, hfin1, hfin2, show (⟨1, by decide⟩ : Fin 16384) = 1 from rfl]
      fin_cases j0
      · -- `j0 = 0`
        change T0 < 22272 at hTj0
        by_cases htie : rB = 0 ∨ rB = 131072
        · have hT02 : T0 = T2 := by
            dsimp only [T0, T2] at hTj0 ⊢; rcases htie with h | h <;> omega
          rcases hbranch2 (hT02 ▸ hTj0) hT02 with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
        · push Not at htie
          right; right; right; left
          have hmodB : 239872 ≤ (ry + rB) % 262144 := by dsimp only [T0] at hTj0; omega
          refine ⟨htie.1, htie.2, hmodB, ?_⟩
          set sft : Fin 16384 := if ry + rB < 262144 then 0 else 1
          have hc1 : (if 262144 ≤ ry + rB then (1 : Fin 16384) else 0) + (if T0 ≤ T0 then 1 else 0) = sft + 1 :=
            carry_ev_self ry rB hry hrB
          have hc2 : (if 262144 ≤ ry + rC then (1 : Fin 16384) else 0) + (if T1 ≤ T0 then 1 else 0) =
              sft + (if rB ≤ rC then 1 else 0) := carry_ev_other ry rB rC hry hrB hrC hTj0 htie.1
          have hc3 : (if 131072 ≤ ry then (1 : Fin 16384) else 0) + (if T2 ≤ T0 then 1 else 0) =
              2 * sft + (if rB < 131072 then 1 else 0) := carry_ev_loop_c5 ry rB hry hrB hTj0 htie.1 htie.2
          change (fun p : Fin 7 × Bool =>
            wordTag (uy + qB + (if 262144 ≤ ry + rB then 1 else 0) + (if T0 ≤ T0 then 1 else 0)) p.1 p.2 +
            wordTag (uy + qC + (if 262144 ≤ ry + rC then 1 else 0) + (if T1 ≤ T0 then 1 else 0)) p.1 p.2 +
            wordTag (2 * uy + (if 131072 ≤ ry then 1 else 0) + (if T2 ≤ T0 then 1 else 0)) p.1 p.2) =
            tag5Fin qB qC (uy + sft) ⟨1 + 2 * (if rB ≤ rC then 1 else 0) + 4 * (if rB < 131072 then 1 else 0), _⟩
          unfold tag5Fin; funext p
          have hb0 : (1 + 2 * (if rB ≤ rC then 1 else 0) + 4 * (if rB < 131072 then 1 else 0)) % 2 = 1 := by
            split_ifs <;> omega
          have hb1 : ((1 + 2 * (if rB ≤ rC then 1 else 0) + 4 * (if rB < 131072 then 1 else 0)) / 2) % 2 =
              if rB ≤ rC then 1 else 0 := by split_ifs <;> omega
          have hb2 : ((1 + 2 * (if rB ≤ rC then 1 else 0) + 4 * (if rB < 131072 then 1 else 0)) / 4) % 2 =
              if rB < 131072 then 1 else 0 := by split_ifs <;> omega
          have hfin2 : (⟨if rB ≤ rC then 1 else 0, by split_ifs <;> omega⟩ : Fin 16384) =
              if rB ≤ rC then 1 else 0 := by split_ifs <;> rfl
          have hfin3 : (⟨if rB < 131072 then 1 else 0, by split_ifs <;> omega⟩ : Fin 16384) =
              if rB < 131072 then 1 else 0 := by split_ifs <;> rfl
          rw [add_assoc (uy + qB), hc1, add_assoc (uy + qC), hc2, add_assoc (2 * uy), hc3]
          simp only [hb0, hb1, hb2, hfin2, hfin3, show (⟨1, by decide⟩ : Fin 16384) = 1 from rfl]
          exact hcongr3 p _ _ _ _ _ _ (by ring) (by ring) (by ring)
      · -- `j0 = 1`
        change T1 < 22272 at hTj0
        by_cases htie : rC = 0 ∨ rC = 131072
        · have hT12 : T1 = T2 := by
            dsimp only [T1, T2] at hTj0 ⊢; rcases htie with h | h <;> omega
          rcases hbranch2 (hT12 ▸ hTj0) hT12 with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
        · push Not at htie
          right; right; right; right
          have hmodC : 239872 ≤ (ry + rC) % 262144 := by dsimp only [T1] at hTj0; omega
          refine ⟨htie.1, htie.2, hmodC, ?_⟩
          set sft : Fin 16384 := if ry + rC < 262144 then 0 else 1
          have hc1 : (if 262144 ≤ ry + rB then (1 : Fin 16384) else 0) + (if T0 ≤ T1 then 1 else 0) =
              sft + (if rC ≤ rB then 1 else 0) := carry_ev_other ry rC rB hry hrC hrB hTj0 htie.1
          have hc2 : (if 262144 ≤ ry + rC then (1 : Fin 16384) else 0) + (if T1 ≤ T1 then 1 else 0) = sft + 1 :=
            carry_ev_self ry rC hry hrC
          have hc3 : (if 131072 ≤ ry then (1 : Fin 16384) else 0) + (if T2 ≤ T1 then 1 else 0) =
              2 * sft + (if rC < 131072 then 1 else 0) := carry_ev_loop_c5 ry rC hry hrC hTj0 htie.1 htie.2
          change (fun p : Fin 7 × Bool =>
            wordTag (uy + qB + (if 262144 ≤ ry + rB then 1 else 0) + (if T0 ≤ T1 then 1 else 0)) p.1 p.2 +
            wordTag (uy + qC + (if 262144 ≤ ry + rC then 1 else 0) + (if T1 ≤ T1 then 1 else 0)) p.1 p.2 +
            wordTag (2 * uy + (if 131072 ≤ ry then 1 else 0) + (if T2 ≤ T1 then 1 else 0)) p.1 p.2) =
            tag5Fin qB qC (uy + sft) ⟨(if rC ≤ rB then 1 else 0) + 2 + 4 * (if rC < 131072 then 1 else 0), _⟩
          unfold tag5Fin; funext p
          have hb0 : ((if rC ≤ rB then 1 else 0) + 2 + 4 * (if rC < 131072 then 1 else 0)) % 2 =
              if rC ≤ rB then 1 else 0 := by split_ifs <;> omega
          have hb1 : (((if rC ≤ rB then 1 else 0) + 2 + 4 * (if rC < 131072 then 1 else 0)) / 2) % 2 = 1 := by
            split_ifs <;> omega
          have hb2 : (((if rC ≤ rB then 1 else 0) + 2 + 4 * (if rC < 131072 then 1 else 0)) / 4) % 2 =
              if rC < 131072 then 1 else 0 := by split_ifs <;> omega
          have hfin1 : (⟨if rC ≤ rB then 1 else 0, by split_ifs <;> omega⟩ : Fin 16384) =
              if rC ≤ rB then 1 else 0 := by split_ifs <;> rfl
          have hfin3 : (⟨if rC < 131072 then 1 else 0, by split_ifs <;> omega⟩ : Fin 16384) =
              if rC < 131072 then 1 else 0 := by split_ifs <;> rfl
          rw [add_assoc (uy + qB), hc1, add_assoc (uy + qC), hc2, add_assoc (2 * uy), hc3]
          simp only [hb0, hb1, hb2, hfin1, hfin3, show (⟨1, by decide⟩ : Fin 16384) = 1 from rfl]
          exact hcongr3 p _ _ _ _ _ _ (by ring) (by ring) (by ring)
      · -- `j0 = 2`
        change T2 < 22272 at hTj0
        rcases hbranch2 hTj0 rfl with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
  · -- `hΨwid`: `Ψ R z xb ≤ Ψwid R z (xb + widen d)`
    intro R z xb d
    refine Finset.prod_le_prod₀ (fun _ _ => qrt_nonneg _) fun i _ => qrt_le_qrt ?_
    set yb := (xb + widen d) i
    set xc := v.get R z c i
    have hδ : (d i).val < 22272 := (d i).isLt
    have hw_eq : yb = xb i + ⟨(d i).val, by omega⟩ := by
      simp only [yb, widen, Pi.add_apply]
    obtain ⟨hqx, hrx⟩ := half_widen (xb i) (δ := (d i).val) (by omega)
    rw [← hw_eq] at hqx hrx
    set ib := (rHalf yb).val / 8192
    set ic := (rHalf xc).val / 8192
    have hib : ib < 32 := by have := (rHalf yb).isLt; omega
    have hic : ic < 32 := by have := (rHalf xc).isLt; omega
    have hrc_lo : 256 * (ic * 32) ≤ (rHalf xc).val := by omega
    have hrc_hi : (rHalf xc).val < 256 * (ic * 32 + 32) := by omega
    have hbox_le : ∀ {b0 b1 : ℕ}, 256 * b0 ≤ (rHalf (xb i)).val → (rHalf (xb i)).val < 256 * b1 → b1 ≤ 1024 →
        Zword (xb i) xc ≤ Zbox (qHalf (xb i)) (qHalf xc) b0 b1 (ic * 32) (ic * 32 + 32) := fun hb0 hb1 hb1_le =>
      Finset.sum_le_sum fun sa _ => Finset.sum_le_sum fun sb _ => Finset.sum_le_sum fun sc _ =>
        Finset.sum_le_sum fun sd _ =>
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul (mul_le_mul
              (w5Exact_le_box (rHalf (xb i)) (rHalf xc) hb0 hb1 hb1_le hrc_lo hrc_hi (by omega) sa)
              (w5Exact_le_box (rHalf (xb i)) (rHalf xc) hb0 hb1 hb1_le hrc_lo hrc_hi (by omega) sb)
              (w5Exact_nonneg _ _ _) (by positivity))
              (w5Exact_le_box (rHalf (xb i)) (rHalf xc) hb0 hb1 hb1_le hrc_lo hrc_hi (by omega) sc)
              (w5Exact_nonneg _ _ _) (by positivity))
              (w5Exact_le_box (rHalf (xb i)) (rHalf xc) hb0 hb1 hb1_le hrc_lo hrc_hi (by omega) sd)
              (w5Exact_nonneg _ _ _) (by positivity))
            (C5Fixed_nonneg _ _ _ _ _ _)
    change Zword (xb i) xc ≤
      if ib * 32 + 32 + 87 ≤ 1024 then Zbox (qHalf yb) (qHalf xc) (ib * 32) (ib * 32 + 32 + 87) (ic * 32) (ic * 32 + 32)
      else Zbox (qHalf yb) (qHalf xc) (ib * 32) 1024 (ic * 32) (ic * 32 + 32) +
           Zbox (qHalf yb + 1) (qHalf xc) 0 (ib * 32 + 32 + 87 - 1024) (ic * 32) (ic * 32 + 32)
    by_cases htop : ib * 32 + 32 + 87 ≤ 1024
    · simp only [htop, ↓reduceIte]
      have hnw : ¬(262144 ≤ (rHalf yb).val + (d i).val) := by omega
      simp only [hnw, ↓reduceIte, add_zero] at hqx
      rw [← hqx]
      exact hbox_le (by omega) (by omega) htop
    · simp only [htop, ↓reduceIte]
      by_cases hwrap : 262144 ≤ (rHalf yb).val + (d i).val
      · simp only [hwrap, ↓reduceIte] at hqx
        rw [← hqx]
        exact le_add_of_nonneg_of_le (hZbox_nn _ _ _ _ _ _) (hbox_le (by omega) (by omega) (by omega))
      · simp only [hwrap, ↓reduceIte, add_zero] at hqx
        rw [← hqx]
        exact le_add_of_le_of_nonneg (hbox_le (by omega) (by omega) le_rfl) (hZbox_nn _ _ _ _ _ _)
  · -- `hQ`: `𝔼 ya, flag (Q R z ya) ≤ (qrt (1/2))^(5516 - w.card) * Ψ R z (v.get R z b)`
    intro R z
    let cnt (i : Suffix) (ya : Word) (z0 : Fin 7 × Bool → ZMod 2) : ℝ :=
      let uy := qHalf ya; let ry := (rHalf ya).val
      let qB := qHalf (v.get R z b i); let rB := (rHalf (v.get R z b i)).val
      let qC := qHalf (v.get R z c i); let rC := (rHalf (v.get R z c i)).val
      let s0 : Fin 8 := ⟨(if 262144 ≤ ry + rB then 1 else 0) +
        2 * (if 262144 ≤ ry + rC then 1 else 0) + 4 * (if 131072 ≤ ry then 1 else 0), by split_ifs <;> omega⟩
      let s2 : Fin 8 := ⟨(if 131072 ≤ rB then 1 else 0) + 2 * (if 131072 ≤ rC then 1 else 0) + 4, by split_ifs <;> omega⟩
      let sftB : Fin 16384 := if ry + rB < 262144 then 0 else 1
      let sB : Fin 8 := ⟨1 + 2 * (if rB ≤ rC then 1 else 0) + 4 * (if rB < 131072 then 1 else 0), by split_ifs <;> omega⟩
      let sftC : Fin 16384 := if ry + rC < 262144 then 0 else 1
      let sC : Fin 8 := ⟨(if rC ≤ rB then 1 else 0) + 2 + 4 * (if rC < 131072 then 1 else 0), by split_ifs <;> omega⟩
      flag (z0 = tag5Fin qB qC uy s0) +
      flag (239872 ≤ ry ∧ z0 = tag5Fin qB qC (uy + 1) 0) +
      flag (108800 ≤ ry ∧ ry < 131072 ∧ z0 = tag5Fin qB qC uy s2) +
      flag (rB ≠ 0 ∧ rB ≠ 131072 ∧ 239872 ≤ (ry + rB) % 262144 ∧ z0 = tag5Fin qB qC (uy + sftB) sB) +
      flag (rC ≠ 0 ∧ rC ≠ 131072 ∧ 239872 ≤ (ry + rC) % 262144 ∧ z0 = tag5Fin qB qC (uy + sftC) sC)
    have hcov_le : ∀ i ya z0, flag (cov (v.get R z b) (v.get R z c) i ya z0) ≤ cnt i ya z0 := fun i ya z0 => by
      dsimp only [cov, cnt]
      have h5 : ∀ a1 a2 a3 a4 a5 : ℝ, a1 + a2 + a3 + a4 + a5 = a1 + (a2 + (a3 + (a4 + a5))) := fun _ _ _ _ _ => by ring
      rw [h5]
      refine (flag_union id).trans (add_le_add le_rfl ?_)
      refine (flag_union id).trans (add_le_add le_rfl ?_)
      refine (flag_union id).trans (add_le_add le_rfl (flag_union id))
    have hsc := space_cover_le_targets w (v.get R z) (cov (v.get R z b) (v.get R z c)) cnt
      (fun _ _ _ => add_nonneg (add_nonneg (add_nonneg (add_nonneg (flag_nonneg _) (flag_nonneg _))
        (flag_nonneg _)) (flag_nonneg _)) (flag_nonneg _)) hcov_le
    refine hsc.trans ?_
    let μ : Suffix → (Fin 7 × Bool → ZMod 2) → ℝ := fun i z0 => 𝔼 ya : Word, cnt i ya z0
    have htl := targets_lf_bound w (v.get R z) μ
      (fun i z0 => Finset.expect_nonneg fun _ _ => add_nonneg (add_nonneg (add_nonneg (add_nonneg (flag_nonneg _)
        (flag_nonneg _)) (flag_nonneg _)) (flag_nonneg _)) (flag_nonneg _))
      (qrt_pos (by norm_num : (0 : ℝ) < 1 / 2)) qrt_half_lt_one
    refine htl.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (qrt_nonneg _) _))
    refine Finset.prod_le_prod₀ (fun i _ => lfFactor_nonneg (qrt_pos (by norm_num)) _ (fun _ => abs_nonneg _)) fun i _ => ?_
    refine (lfFactor_le_l4 _ (fun _ => abs_nonneg _)).trans (qrt_le_qrt ?_)
    set qB := qHalf (v.get R z b i); set rB := rHalf (v.get R z b i)
    set qC := qHalf (v.get R z c i); set rC := rHalf (v.get R z c i)
    have hwalsh : ∀ ξ : Fin 7 × Bool → ZMod 2,
        (∑ z0 : Fin 7 × Bool → ZMod 2, μ i z0 * chi ξ z0) =
          ∑ s : Fin 8, w5Exact rB rC s * (𝔼 u : Fin 16384, chi ξ (tag5Fin qB qC u s)) := by
      intro ξ
      have hsw : (∑ z0 : Fin 7 × Bool → ZMod 2, μ i z0 * chi ξ z0) =
          𝔼 ya : Word, ∑ z0 : Fin 7 × Bool → ZMod 2, cnt i ya z0 * chi ξ z0 := by
        simp only [μ, Finset.expect_mul]; rw [← Finset.expect_sum_comm]
      rw [hsw]
      have h1 : ∀ (P : Prop) (z1 : Fin 7 × Bool → ZMod 2),
          (∑ z0 : Fin 7 × Bool → ZMod 2, flag (P ∧ z0 = z1) * chi ξ z0) = flag P * chi ξ z1 := fun P z1 => by
        rw [Finset.sum_eq_single z1]
        · by_cases hP : P <;> simp [flag, hP]
        · intro z0 _ hz0; rw [flag_false (fun h => hz0 h.2), zero_mul]
        · intro h; exact absurd (Finset.mem_univ z1) h
      have h1' : ∀ z1 : Fin 7 × Bool → ZMod 2,
          (∑ z0 : Fin 7 × Bool → ZMod 2, flag (z0 = z1) * chi ξ z0) = chi ξ z1 := fun z1 => by
        rw [Finset.sum_eq_single z1]
        · rw [flag_true rfl, one_mul]
        · intro z0 _ hz0; rw [flag_false hz0, zero_mul]
        · intro h; exact absurd (Finset.mem_univ z1) h
      have hpt : ∀ ya : Word,
          (∑ z0 : Fin 7 × Bool → ZMod 2, cnt i ya z0 * chi ξ z0) =
          let uy := qHalf ya; let ry := (rHalf ya).val
          let s0 : Fin 8 := ⟨(if 262144 ≤ ry + rB.val then 1 else 0) +
            2 * (if 262144 ≤ ry + rC.val then 1 else 0) + 4 * (if 131072 ≤ ry then 1 else 0), by split_ifs <;> omega⟩
          let s2 : Fin 8 := ⟨(if 131072 ≤ rB.val then 1 else 0) + 2 * (if 131072 ≤ rC.val then 1 else 0) + 4, by split_ifs <;> omega⟩
          let sftB : Fin 16384 := if ry + rB.val < 262144 then 0 else 1
          let sB : Fin 8 := ⟨1 + 2 * (if rB.val ≤ rC.val then 1 else 0) + 4 * (if rB.val < 131072 then 1 else 0), by split_ifs <;> omega⟩
          let sftC : Fin 16384 := if ry + rC.val < 262144 then 0 else 1
          let sC : Fin 8 := ⟨(if rC.val ≤ rB.val then 1 else 0) + 2 + 4 * (if rC.val < 131072 then 1 else 0), by split_ifs <;> omega⟩
          chi ξ (tag5Fin qB qC uy s0) +
          flag (239872 ≤ ry) * chi ξ (tag5Fin qB qC (uy + 1) 0) +
          flag (108800 ≤ ry ∧ ry < 131072) * chi ξ (tag5Fin qB qC uy s2) +
          flag (rB.val ≠ 0 ∧ rB.val ≠ 131072 ∧ 239872 ≤ (ry + rB.val) % 262144) * chi ξ (tag5Fin qB qC (uy + sftB) sB) +
          flag (rC.val ≠ 0 ∧ rC.val ≠ 131072 ∧ 239872 ≤ (ry + rC.val) % 262144) * chi ξ (tag5Fin qB qC (uy + sftC) sC) := by
        intro ya
        simp only [cnt, add_mul, Finset.sum_add_distrib, h1', ← and_assoc, h1]; rfl
      simp_rw [hpt]
      let s2 : Fin 8 := ⟨(if 131072 ≤ rB.val then 1 else 0) + 2 * (if 131072 ≤ rC.val then 1 else 0) + 4, by split_ifs <;> omega⟩
      let sB : Fin 8 := ⟨1 + 2 * (if rB.val ≤ rC.val then 1 else 0) + 4 * (if rB.val < 131072 then 1 else 0), by split_ifs <;> omega⟩
      let sC : Fin 8 := ⟨(if rC.val ≤ rB.val then 1 else 0) + 2 + 4 * (if rC.val < 131072 then 1 else 0), by split_ifs <;> omega⟩
      let g (p : Fin 16384 × Fin 262144) : ℝ :=
        let s0 : Fin 8 := ⟨(if 262144 ≤ p.2.val + rB.val then 1 else 0) +
          2 * (if 262144 ≤ p.2.val + rC.val then 1 else 0) + 4 * (if 131072 ≤ p.2.val then 1 else 0), by split_ifs <;> omega⟩
        let sftB : Fin 16384 := if p.2.val + rB.val < 262144 then 0 else 1
        let sftC : Fin 16384 := if p.2.val + rC.val < 262144 then 0 else 1
        chi ξ (tag5Fin qB qC p.1 s0) +
        flag (239872 ≤ p.2.val) * chi ξ (tag5Fin qB qC (p.1 + 1) 0) +
        flag (108800 ≤ p.2.val ∧ p.2.val < 131072) * chi ξ (tag5Fin qB qC p.1 s2) +
        flag (rB.val ≠ 0 ∧ rB.val ≠ 131072 ∧ 239872 ≤ (p.2.val + rB.val) % 262144) * chi ξ (tag5Fin qB qC (p.1 + sftB) sB) +
        flag (rC.val ≠ 0 ∧ rC.val ≠ 131072 ∧ 239872 ≤ (p.2.val + rC.val) % 262144) * chi ξ (tag5Fin qB qC (p.1 + sftC) sC)
      rw [Fintype.expect_equiv qrHalfEquiv (fun ya => g (qHalf ya, rHalf ya)) g (fun _ => rfl),
        ← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
      dsimp only [g]
      have hsh : ∀ (sft : Fin 16384) (s : Fin 8),
          (𝔼 u : Fin 16384, chi ξ (tag5Fin qB qC (u + sft) s)) =
            𝔼 u : Fin 16384, chi ξ (tag5Fin qB qC u s) := fun sft s =>
        Fintype.expect_equiv (Equiv.addRight sft) _ _ fun _ => rfl
      have hcnt239 : (𝔼 ry : Fin 262144, flag (239872 ≤ ry.val)) = (87 / 1024 : ℝ) := by
        rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
        have hcard : (∑ ry : Fin 262144, flag (239872 ≤ ry.val)) = 22272 := by
          have h1a : (∑ ry : Fin 262144, flag (239872 ≤ ry.val)) =
              ((Finset.univ.filter (fun ry : Fin 262144 => 239872 ≤ ry.val)).card : ℝ) := by
            rw [Finset.card_filter, Nat.cast_sum]
            exact Finset.sum_congr rfl fun r _ => by unfold flag; split <;> simp
          rw [h1a]
          have h2a : (Finset.univ.filter (fun ry : Fin 262144 => 239872 ≤ ry.val)).card = 22272 := by
            have hbij : (Finset.univ.filter (fun ry : Fin 262144 => 239872 ≤ ry.val)) =
                (Finset.univ : Finset (Fin 22272)).image (fun k => ⟨239872 + k.val, by have := k.isLt; omega⟩) := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              exact ⟨fun hr => ⟨⟨r.val - 239872, by have := r.isLt; omega⟩, Fin.ext (by dsimp only; omega)⟩,
                fun ⟨k, hk⟩ => by have := congrArg Fin.val hk; dsimp only at this; omega⟩
            rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
              have := congrArg Fin.val h; dsimp only at this; omega)), Finset.card_univ, Fintype.card_fin]
          exact_mod_cast h2a
        rw [hcard]; norm_num
      have hcnt108 : (𝔼 ry : Fin 262144, flag (108800 ≤ ry.val ∧ ry.val < 131072)) = (87 / 1024 : ℝ) := by
        rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
        have hcard : (∑ ry : Fin 262144, flag (108800 ≤ ry.val ∧ ry.val < 131072)) = 22272 := by
          have h1a : (∑ ry : Fin 262144, flag (108800 ≤ ry.val ∧ ry.val < 131072)) =
              ((Finset.univ.filter (fun ry : Fin 262144 => 108800 ≤ ry.val ∧ ry.val < 131072)).card : ℝ) := by
            rw [Finset.card_filter, Nat.cast_sum]
            exact Finset.sum_congr rfl fun r _ => by unfold flag; split <;> simp
          rw [h1a]
          have h2a : (Finset.univ.filter (fun ry : Fin 262144 => 108800 ≤ ry.val ∧ ry.val < 131072)).card = 22272 := by
            have hbij : (Finset.univ.filter (fun ry : Fin 262144 => 108800 ≤ ry.val ∧ ry.val < 131072)) =
                (Finset.univ : Finset (Fin 22272)).image (fun k => ⟨108800 + k.val, by have := k.isLt; omega⟩) := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              exact ⟨fun hr => ⟨⟨r.val - 108800, by omega⟩, Fin.ext (by dsimp only; omega)⟩,
                fun ⟨k, hk⟩ => by have := congrArg Fin.val hk; dsimp only at this; have := k.isLt; omega⟩
            rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
              have := congrArg Fin.val h; dsimp only at this; omega)), Finset.card_univ, Fintype.card_fin]
          exact_mod_cast h2a
        rw [hcard]; norm_num
      have hcnt_sh : ∀ r0 : Fin 262144, (𝔼 ry : Fin 262144, flag (239872 ≤ (ry.val + r0.val) % 262144)) = (87 / 1024 : ℝ) :=
        fun r0 => by
          rw [Fintype.expect_equiv (Equiv.addRight r0) _ (fun ry : Fin 262144 => flag (239872 ≤ ry.val))
            (fun ry => by simp only [Equiv.coe_addRight, Fin.val_add])]
          exact hcnt239
      let E (s : Fin 8) : ℝ := 𝔼 u : Fin 16384, chi ξ (tag5Fin qB qC u s)
      have hinner : ∀ ry : Fin 262144,
          (𝔼 u : Fin 16384,
            let s0 : Fin 8 := ⟨(if 262144 ≤ ry.val + rB.val then 1 else 0) +
              2 * (if 262144 ≤ ry.val + rC.val then 1 else 0) + 4 * (if 131072 ≤ ry.val then 1 else 0), by split_ifs <;> omega⟩
            let sftB : Fin 16384 := if ry.val + rB.val < 262144 then 0 else 1
            let sftC : Fin 16384 := if ry.val + rC.val < 262144 then 0 else 1
            chi ξ (tag5Fin qB qC u s0) +
            flag (239872 ≤ ry.val) * chi ξ (tag5Fin qB qC (u + 1) 0) +
            flag (108800 ≤ ry.val ∧ ry.val < 131072) * chi ξ (tag5Fin qB qC u s2) +
            flag (rB.val ≠ 0 ∧ rB.val ≠ 131072 ∧ 239872 ≤ (ry.val + rB.val) % 262144) * chi ξ (tag5Fin qB qC (u + sftB) sB) +
            flag (rC.val ≠ 0 ∧ rC.val ≠ 131072 ∧ 239872 ≤ (ry.val + rC.val) % 262144) * chi ξ (tag5Fin qB qC (u + sftC) sC)) =
          (∑ s : Fin 8, flag ((if 262144 ≤ ry.val + rB.val then 1 else 0) = s.val % 2 ∧
              (if 262144 ≤ ry.val + rC.val then 1 else 0) = (s.val / 2) % 2 ∧
              (if 131072 ≤ ry.val then 1 else 0) = (s.val / 4) % 2) * E s) +
          flag (239872 ≤ ry.val) * E 0 +
          flag (108800 ≤ ry.val ∧ ry.val < 131072) * E s2 +
          flag (rB.val ≠ 0 ∧ rB.val ≠ 131072) * flag (239872 ≤ (ry.val + rB.val) % 262144) * E sB +
          flag (rC.val ≠ 0 ∧ rC.val ≠ 131072) * flag (239872 ≤ (ry.val + rC.val) % 262144) * E sC := by
        intro ry
        have hE : ∀ s : Fin 8, (𝔼 u : Fin 16384, chi ξ (tag5Fin qB qC u s)) = E s := fun _ => rfl
        simp only [Finset.expect_add_distrib, ← Finset.mul_expect, hsh, hE]
        have hfl_and3 : ∀ P1 P2 P3 : Prop, flag (P1 ∧ P2 ∧ P3) = flag (P1 ∧ P2) * flag P3 := fun P1 P2 P3 => by
          by_cases h1 : P1 <;> by_cases h2 : P2 <;> by_cases h3 : P3 <;> simp [flag, h1, h2, h3]
        rw [hfl_and3 (rB.val ≠ 0), hfl_and3 (rC.val ≠ 0)]
        let s0 : Fin 8 := ⟨(if 262144 ≤ ry.val + rB.val then 1 else 0) +
          2 * (if 262144 ≤ ry.val + rC.val then 1 else 0) + 4 * (if 131072 ≤ ry.val then 1 else 0), by split_ifs <;> omega⟩
        have hhead : E s0 = ∑ s : Fin 8, flag ((if 262144 ≤ ry.val + rB.val then 1 else 0) = s.val % 2 ∧
            (if 262144 ≤ ry.val + rC.val then 1 else 0) = (s.val / 2) % 2 ∧
            (if 131072 ≤ ry.val then 1 else 0) = (s.val / 4) % 2) * E s := by
          rw [Finset.sum_eq_single s0]
          · have hs0p : (if 262144 ≤ ry.val + rB.val then 1 else 0) = s0.val % 2 ∧
                (if 262144 ≤ ry.val + rC.val then 1 else 0) = (s0.val / 2) % 2 ∧
                (if 131072 ≤ ry.val then 1 else 0) = (s0.val / 4) % 2 := by
              dsimp only [s0]; split_ifs <;> omega
            rw [flag_true hs0p, one_mul]
          · intro s _ hs
            have hne : ¬((if 262144 ≤ ry.val + rB.val then 1 else 0) = s.val % 2 ∧
                (if 262144 ≤ ry.val + rC.val then 1 else 0) = (s.val / 2) % 2 ∧
                (if 131072 ≤ ry.val then 1 else 0) = (s.val / 4) % 2) := by
              intro hc; apply hs; apply Fin.ext; dsimp only [s0]; have := s.isLt; omega
            rw [flag_false hne, zero_mul]
          · intro h; exact absurd (Finset.mem_univ s0) h
        exact congrArg (fun t => t + flag (239872 ≤ ry.val) * E 0 +
          flag (108800 ≤ ry.val ∧ ry.val < 131072) * E s2 +
          flag (rB.val ≠ 0 ∧ rB.val ≠ 131072) * flag (239872 ≤ (ry.val + rB.val) % 262144) * E sB +
          flag (rC.val ≠ 0 ∧ rC.val ≠ 131072) * flag (239872 ≤ (ry.val + rC.val) % 262144) * E sC) hhead
      simp_rw [hinner, Finset.expect_add_distrib, ← Finset.expect_mul, Finset.expect_sum_comm, ← Finset.expect_mul]
      rw [hcnt239, hcnt108, ← Finset.mul_expect, hcnt_sh rB, ← Finset.mul_expect, hcnt_sh rC]
      have hterm0 : (87 / 1024 : ℝ) * E 0 = ∑ s : Fin 8, flag (s.val = 0) * (87 / 1024 : ℝ) * E s := by
        rw [Finset.sum_eq_single (0 : Fin 8)]
        · have h0 : (0 : Fin 8).val = 0 := rfl; rw [flag_true h0, one_mul]
        · intro s _ hs; rw [flag_false (fun h : s.val = 0 => hs (Fin.ext h)), zero_mul, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hterm2 : (87 / 1024 : ℝ) * E s2 = ∑ s : Fin 8,
          flag ((s.val / 4) % 2 = 1 ∧ (if 131072 ≤ rB.val then 1 else 0) = s.val % 2 ∧
                (if 131072 ≤ rC.val then 1 else 0) = (s.val / 2) % 2) * (87 / 1024 : ℝ) * E s := by
        rw [Finset.sum_eq_single s2]
        · have hp : (s2.val / 4) % 2 = 1 ∧ (if 131072 ≤ rB.val then 1 else 0) = s2.val % 2 ∧
              (if 131072 ≤ rC.val then 1 else 0) = (s2.val / 2) % 2 := by dsimp only [s2]; split_ifs <;> omega
          rw [flag_true hp, one_mul]
        · intro s _ hs
          have hne : ¬((s.val / 4) % 2 = 1 ∧ (if 131072 ≤ rB.val then 1 else 0) = s.val % 2 ∧
              (if 131072 ≤ rC.val then 1 else 0) = (s.val / 2) % 2) := by
            intro hc; apply hs; apply Fin.ext; dsimp only [s2]; have := s.isLt; omega
          rw [flag_false hne, zero_mul, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      have htermB : flag (rB.val ≠ 0 ∧ rB.val ≠ 131072) * (87 / 1024 : ℝ) * E sB = ∑ s : Fin 8,
          flag (rB.val ≠ 0 ∧ rB.val ≠ 131072 ∧ s.val % 2 = 1 ∧
                (if rB.val ≤ rC.val then 1 else 0) = (s.val / 2) % 2 ∧
                (if rB.val < 131072 then 1 else 0) = (s.val / 4) % 2) * (87 / 1024 : ℝ) * E s := by
        rw [Finset.sum_eq_single sB]
        · have hp : sB.val % 2 = 1 ∧ (if rB.val ≤ rC.val then 1 else 0) = (sB.val / 2) % 2 ∧
              (if rB.val < 131072 then 1 else 0) = (sB.val / 4) % 2 := by dsimp only [sB]; split_ifs <;> omega
          by_cases hB : rB.val ≠ 0 ∧ rB.val ≠ 131072
          · rw [flag_true hB, flag_true ⟨hB.1, hB.2, hp⟩]
          · rw [flag_false hB, flag_false (fun h => hB ⟨h.1, h.2.1⟩)]
        · intro s _ hs
          have hne : ¬(rB.val ≠ 0 ∧ rB.val ≠ 131072 ∧ s.val % 2 = 1 ∧
              (if rB.val ≤ rC.val then 1 else 0) = (s.val / 2) % 2 ∧
              (if rB.val < 131072 then 1 else 0) = (s.val / 4) % 2) := by
            intro hc; apply hs; apply Fin.ext; dsimp only [sB]; have := s.isLt; omega
          rw [flag_false hne, zero_mul, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      have htermC : flag (rC.val ≠ 0 ∧ rC.val ≠ 131072) * (87 / 1024 : ℝ) * E sC = ∑ s : Fin 8,
          flag (rC.val ≠ 0 ∧ rC.val ≠ 131072 ∧ (s.val / 2) % 2 = 1 ∧
                (if rC.val ≤ rB.val then 1 else 0) = s.val % 2 ∧
                (if rC.val < 131072 then 1 else 0) = (s.val / 4) % 2) * (87 / 1024 : ℝ) * E s := by
        rw [Finset.sum_eq_single sC]
        · have hp : (sC.val / 2) % 2 = 1 ∧ (if rC.val ≤ rB.val then 1 else 0) = sC.val % 2 ∧
              (if rC.val < 131072 then 1 else 0) = (sC.val / 4) % 2 := by dsimp only [sC]; split_ifs <;> omega
          by_cases hC : rC.val ≠ 0 ∧ rC.val ≠ 131072
          · rw [flag_true hC, flag_true ⟨hC.1, hC.2, hp⟩]
          · rw [flag_false hC, flag_false (fun h => hC ⟨h.1, h.2.1⟩)]
        · intro s _ hs
          have hne : ¬(rC.val ≠ 0 ∧ rC.val ≠ 131072 ∧ (s.val / 2) % 2 = 1 ∧
              (if rC.val ≤ rB.val then 1 else 0) = s.val % 2 ∧
              (if rC.val < 131072 then 1 else 0) = (s.val / 4) % 2) := by
            intro hc; apply hs; apply Fin.ext; dsimp only [sC]; have := s.isLt; omega
          rw [flag_false hne, zero_mul, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hterm0, hterm2, htermB, htermC]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => by unfold w5Exact; ring
    have habs4 : ∀ ξ : Fin 7 × Bool → ZMod 2,
        |∑ z0 : Fin 7 × Bool → ZMod 2, μ i z0 * chi ξ z0| ^ 4 =
        (∑ s : Fin 8, w5Exact rB rC s * (𝔼 u : Fin 16384, chi ξ (tag5Fin qB qC u s))) ^ 4 := fun ξ => by
      rw [hwalsh ξ, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    simp_rw [habs4]
    rw [fourier4_case5_eq qB qC (w5Exact rB rC)]
  · -- `hE`: `𝔼 yb : Space, Ψwid R z yb ≤ (235 / 100)^394`
    intro R z
    rw [expect_prod_pi (fun i (w : Word) => qrt (Zwid w (v.get R z c i)))]
    have hprod : (235 / 100 : ℝ) ^ 394 = ∏ _i : Suffix, (235 / 100 : ℝ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl
    rw [hprod]
    refine Finset.prod_le_prod₀ (fun _ _ => Finset.expect_nonneg fun _ _ => qrt_nonneg _) fun i _ => ?_
    set xc := v.get R z c i
    set qC := qHalf xc
    set ic : Fin 32 := ⟨(rHalf xc).val / 8192, by have := (rHalf xc).isLt; omega⟩
    obtain ⟨rcol, hrval, hrsum⟩ := checkCol32_extract ic
    -- Split `Word` into `(Fin 16384 × (Fin 32 × Fin 8192))` via `qrHalfEquiv`
    let split32 : Word ≃ (Fin 32 × Fin 8192) × Fin 16384 :=
      { toFun := fun w => ((⟨(rHalf w).val / 8192, by have := (rHalf w).isLt; omega⟩,
                            ⟨(rHalf w).val % 8192, Nat.mod_lt _ (by decide)⟩), qHalf w)
        invFun := fun p => qrHalfEquiv.symm (p.2, ⟨8192 * p.1.1.val + p.1.2.val, by
          have := p.1.1.isLt; have := p.1.2.isLt; omega⟩)
        left_inv := fun w => by
          have h1 : (⟨8192 * ((rHalf w).val / 8192) + (rHalf w).val % 8192, by
            have := (rHalf w).isLt; omega⟩ : Fin 262144) = rHalf w := Fin.ext (by dsimp only; omega)
          change qrHalfEquiv.symm (qHalf w, _) = w
          rw [h1]; exact qrHalfEquiv.left_inv w
        right_inv := fun ⟨⟨ib, rem⟩, q⟩ => by
          have hqr := qrHalfEquiv.right_inv (q, ⟨8192 * ib.val + rem.val, by
            have := ib.isLt; have := rem.isLt; omega⟩)
          have hq : qHalf (qrHalfEquiv.symm (q, ⟨8192 * ib.val + rem.val, by
            have := ib.isLt; have := rem.isLt; omega⟩)) = q := congrArg Prod.fst hqr
          have hr : (rHalf (qrHalfEquiv.symm (q, ⟨8192 * ib.val + rem.val, by
            have := ib.isLt; have := rem.isLt; omega⟩))).val = 8192 * ib.val + rem.val :=
            congrArg (fun p => p.2.val) hqr
          have hrem := rem.isLt
          refine Prod.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) hq <;> dsimp only <;> rw [hr] <;> omega }
    let ZwidBin (ib : Fin 32) (qB' : Fin 16384) : ℝ :=
      let yLo := ib.val * 32; let yHi := yLo + 32
      let cLo := ic.val * 32; let cHi := cLo + 32
      if yHi + 87 ≤ 1024 then Zbox qB' qC yLo (yHi + 87) cLo cHi
      else Zbox qB' qC yLo 1024 cLo cHi + Zbox (qB' + 1) qC 0 (yHi + 87 - 1024) cLo cHi
    rw [Fintype.expect_equiv split32 (fun w => qrt (Zwid w xc))
      (fun p => qrt (ZwidBin p.1.1 p.2)) (fun _ => rfl),
      ← Finset.univ_product_univ, Finset.expect_product, ← Finset.univ_product_univ, Finset.expect_product]
    simp only [Fintype.expect_const]
    have hEbox : ∀ b0 b1 c0 c1 : ℕ,
        (𝔼 qB' : Fin 16384, Zbox qB' qC b0 b1 c0 c1) ≤
          (evalBoxClean litStMv6 b0 b1 c0 c1 : ℝ) / (2 : ℝ) ^ 96 := by
      intro b0 b1 c0 c1
      unfold Zbox
      simp_rw [Finset.expect_sum_comm, ← Finset.mul_expect]
      have hle :
          (∑ sa : Fin 8, ∑ sb : Fin 8, ∑ sc : Fin 8, ∑ sd : Fin 8,
            (((o8Get (intervalW1024Clean b0 b1 c0 c1) sa.val : ℕ) : ℝ) / 1024) *
            (((o8Get (intervalW1024Clean b0 b1 c0 c1) sb.val : ℕ) : ℝ) / 1024) *
            (((o8Get (intervalW1024Clean b0 b1 c0 c1) sc.val : ℕ) : ℝ) / 1024) *
            (((o8Get (intervalW1024Clean b0 b1 c0 c1) sd.val : ℕ) : ℝ) / 1024) *
            (𝔼 qB' : Fin 16384, C5Fixed qB' qC sa sb sc sd)) ≤
          ∑ sa : Fin 8, ∑ sb : Fin 8, ∑ sc : Fin 8, ∑ sd : Fin 8,
            (((o8Get (intervalW1024Clean b0 b1 c0 c1) sa.val : ℕ) : ℝ) / 1024) *
            (((o8Get (intervalW1024Clean b0 b1 c0 c1) sb.val : ℕ) : ℝ) / 1024) *
            (((o8Get (intervalW1024Clean b0 b1 c0 c1) sc.val : ℕ) : ℝ) / 1024) *
            (((o8Get (intervalW1024Clean b0 b1 c0 c1) sd.val : ℕ) : ℝ) / 1024) *
            ((getSym84 sym84_7 sa.val sb.val sc.val sd.val : ℝ) / (2 : ℝ) ^ 56) :=
        Finset.sum_le_sum fun sa _ => Finset.sum_le_sum fun sb _ => Finset.sum_le_sum fun sc _ =>
          Finset.sum_le_sum fun sd _ =>
            mul_le_mul_of_nonneg_left (expect_C5Fixed_le qC sa sb sc sd) (by positivity)
      refine hle.trans_eq ?_
      have heval : evalBoxClean litStMv6 b0 b1 c0 c1 =
          ∑ sa : Fin 8, ∑ sb : Fin 8, ∑ sc : Fin 8, ∑ sd : Fin 8,
            getSym84 sym84_7 sa.val sb.val sc.val sd.val *
            o8Get (intervalW1024Clean b0 b1 c0 c1) sa.val *
            o8Get (intervalW1024Clean b0 b1 c0 c1) sb.val *
            o8Get (intervalW1024Clean b0 b1 c0 c1) sc.val *
            o8Get (intervalW1024Clean b0 b1 c0 c1) sd.val := by
        unfold evalBoxClean
        cases hbox : intervalW1024Clean b0 b1 c0 c1 with
        | mk w0 w1 w2 w3 w4 w5 w6 w7 =>
          have := sumWPoly4_eq_fin8 (fun s : Fin 8 => o8Get (O8.mk w0 w1 w2 w3 w4 w5 w6 w7) s.val)
          change sumWPoly4 litStMv6 w0 w1 w2 w3 w4 w5 w6 w7 0 = _
          exact this
      rw [heval]
      simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun sa _ => Finset.sum_congr rfl fun sb _ =>
        Finset.sum_congr rfl fun sc _ => Finset.sum_congr rfl fun sd _ => by ring
    have hib_le : ∀ ib : Fin 32, (𝔼 qB' : Fin 16384, qrt (ZwidBin ib qB')) ≤ (rcol ib : ℝ) / 64 := by
      intro ib
      have hnn : ∀ qB', 0 ≤ ZwidBin ib qB' := fun qB' => by
        dsimp only [ZwidBin]; split_ifs
        · exact hZbox_nn _ _ _ _ _ _
        · exact add_nonneg (hZbox_nn _ _ _ _ _ _) (hZbox_nn _ _ _ _ _ _)
      refine (expect_qrt_le _ hnn).trans (qrt_le_of_le_pow_four (by positivity) ?_)
      have hEZ : (𝔼 qB' : Fin 16384, ZwidBin ib qB') ≤ ((rcol ib : ℝ) / 64) ^ 4 := by
        have hbox_val := hrval ib
        dsimp only [ZwidBin]
        split_ifs with hle
        · refine (hEbox _ _ _ _).trans ?_
          rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          have hle' := hbox_val
          simp only [hle, ↓reduceIte] at hle'
          have hcast : (evalBoxClean litStMv6 (ib.val * 32) (ib.val * 32 + 32 + 87) (ic.val * 32) (ic.val * 32 + 32) : ℝ) ≤
              (rcol ib : ℝ) ^ 4 * (2 : ℝ) ^ 72 := by
            have h := Nat.cast_le (α := ℝ).mpr hle'
            simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h; exact h
          have hpow : (2 : ℝ) ^ 72 * (64 : ℝ) ^ 4 = (2 : ℝ) ^ 96 := by norm_num
          calc (evalBoxClean litStMv6 (ib.val * 32) (ib.val * 32 + 32 + 87) (ic.val * 32) (ic.val * 32 + 32) : ℝ) * (64 : ℝ) ^ 4
              ≤ ((rcol ib : ℝ) ^ 4 * (2 : ℝ) ^ 72) * (64 : ℝ) ^ 4 :=
                mul_le_mul_of_nonneg_right hcast (by positivity)
            _ = (rcol ib : ℝ) ^ 4 * (2 : ℝ) ^ 96 := by rw [mul_assoc, hpow]
        · rw [Finset.expect_add_distrib]
          have hsh1 : (𝔼 qB' : Fin 16384, Zbox (qB' + 1) qC 0 (ib.val * 32 + 32 + 87 - 1024) (ic.val * 32) (ic.val * 32 + 32)) =
              𝔼 qB' : Fin 16384, Zbox qB' qC 0 (ib.val * 32 + 32 + 87 - 1024) (ic.val * 32) (ic.val * 32 + 32) :=
            Fintype.expect_equiv (Equiv.addRight (1 : Fin 16384)) _ _ fun _ => rfl
          rw [hsh1]
          refine (add_le_add (hEbox _ _ _ _) (hEbox _ _ _ _)).trans ?_
          rw [← add_div, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          have hle' := hbox_val
          simp only [hle, ↓reduceIte] at hle'
          have hcast : (evalBoxClean litStMv6 (ib.val * 32) 1024 (ic.val * 32) (ic.val * 32 + 32) : ℝ) +
              (evalBoxClean litStMv6 0 (ib.val * 32 + 32 + 87 - 1024) (ic.val * 32) (ic.val * 32 + 32) : ℝ) ≤
              (rcol ib : ℝ) ^ 4 * (2 : ℝ) ^ 72 := by
            have h := Nat.cast_le (α := ℝ).mpr hle'
            simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h; exact h
          have hpow : (2 : ℝ) ^ 72 * (64 : ℝ) ^ 4 = (2 : ℝ) ^ 96 := by norm_num
          calc ((evalBoxClean litStMv6 (ib.val * 32) 1024 (ic.val * 32) (ic.val * 32 + 32) : ℝ) +
                (evalBoxClean litStMv6 0 (ib.val * 32 + 32 + 87 - 1024) (ic.val * 32) (ic.val * 32 + 32) : ℝ)) * (64 : ℝ) ^ 4
              ≤ ((rcol ib : ℝ) ^ 4 * (2 : ℝ) ^ 72) * (64 : ℝ) ^ 4 :=
                mul_le_mul_of_nonneg_right hcast (by positivity)
            _ = (rcol ib : ℝ) ^ 4 * (2 : ℝ) ^ 96 := by rw [mul_assoc, hpow]
      exact hEZ
    refine (Finset.expect_le_expect fun ib _ => hib_le ib).trans ?_
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← Finset.sum_div, div_div]
    have hsum_r : (∑ ib : Fin 32, (rcol ib : ℝ)) ≤ 4812 := by
      rw [← Nat.cast_sum]; exact Nat.cast_le.mpr hrsum
    push_cast
    linarith

/-! ### `r = 3 + loop` (`branch_r3_loop`) -/

private theorem cert_r3l_40_nat : 1111 * 2155 ^ 2 * 2056254720 ≤ 40 * 16 ^ 7 * 1024 ^ 3 := by
  decide +kernel

private theorem cert_r3l_40_real :
    (1111 / 1024 : ℝ) * (2155 / 1024 : ℝ) ^ 2 * ((2056254720 : ℝ) / (16 : ℝ) ^ 7) ≤ 40 := by
  have h : ((1111 * 2155 ^ 2 * 2056254720 : ℕ) : ℝ) ≤ ((40 * 16 ^ 7 * 1024 ^ 3 : ℕ) : ℝ) :=
    Nat.cast_le.mpr cert_r3l_40_nat
  push_cast at h
  rw [show (1111 / 1024 : ℝ) * (2155 / 1024 : ℝ) ^ 2 * (2056254720 / 16 ^ 7) =
      (1111 * 2155 ^ 2 * 2056254720) / (16 ^ 7 * 1024 ^ 3) by ring]
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Helper state for `ev1` (`j0 = 0`, `rB > 0`) in `r = 3 + loop`. -/
private def sEv1 (rC rD : Fin 262144) (x : ℕ) : Fin 16 :=
  ⟨1 + 2 * (if x ≤ rC.val then 1 else 0) + 4 * (if x ≤ rD.val then 1 else 0) +
    8 * (if x ≤ 131072 then 1 else 0), by split_ifs <;> omega⟩

private theorem sEv1_mem_four (rC rD : Fin 262144) {x : ℕ} (hx : 1 ≤ x) :
    sEv1 rC rD x ∈ ({sEv1 rC rD 1, sEv1 rC rD (rC.val + 1), sEv1 rC rD (rD.val + 1), sEv1 rC rD 131073} : Finset (Fin 16)) := by
  by_cases h1 : x ≤ rC.val <;> by_cases h2 : x ≤ rD.val <;> by_cases h3 : x ≤ 131072
  · simp only [Finset.mem_insert, Finset.mem_singleton]; left
    apply Fin.ext; unfold sEv1; simp only [h1, h2, h3, ↓reduceIte]
    split_ifs <;> omega
  · simp only [Finset.mem_insert, Finset.mem_singleton]; right; right; right
    apply Fin.ext; unfold sEv1; simp only [h1, h2, h3, ↓reduceIte]
    split_ifs <;> omega
  · simp only [Finset.mem_insert, Finset.mem_singleton]; right; right; left
    apply Fin.ext; unfold sEv1; simp only [h1, h2, h3, ↓reduceIte]
    split_ifs <;> omega
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hcmp : rD.val ≤ 131072
    · right; right; right; apply Fin.ext; unfold sEv1; simp only [h1, h2, h3, ↓reduceIte]; split_ifs <;> omega
    · right; right; left; apply Fin.ext; unfold sEv1; simp only [h1, h2, h3, ↓reduceIte]; split_ifs <;> omega
  · simp only [Finset.mem_insert, Finset.mem_singleton]; right; left
    apply Fin.ext; unfold sEv1; simp only [h1, h2, h3, ↓reduceIte]; split_ifs <;> omega
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hcmp : rC.val ≤ 131072
    · right; right; right; apply Fin.ext; unfold sEv1; simp only [h1, h2, h3, ↓reduceIte]; split_ifs <;> omega
    · right; left; apply Fin.ext; unfold sEv1; simp only [h1, h2, h3, ↓reduceIte]; split_ifs <;> omega
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hcmp : rC.val ≤ rD.val
    · right; right; left; apply Fin.ext; unfold sEv1; simp only [h1, h2, h3, ↓reduceIte]; split_ifs <;> omega
    · right; left; apply Fin.ext; unfold sEv1; simp only [h1, h2, h3, ↓reduceIte]; split_ifs <;> omega
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hc1 : rC.val ≤ rD.val
    · by_cases hc2 : rD.val ≤ 131072
      · right; right; right; apply Fin.ext; unfold sEv1; simp only [h1, h2, h3, ↓reduceIte]; split_ifs <;> omega
      · right; right; left; apply Fin.ext; unfold sEv1; simp only [h1, h2, h3, ↓reduceIte]; split_ifs <;> omega
    · by_cases hc2 : rC.val ≤ 131072
      · right; right; right; apply Fin.ext; unfold sEv1; simp only [h1, h2, h3, ↓reduceIte]; split_ifs <;> omega
      · right; left; apply Fin.ext; unfold sEv1; simp only [h1, h2, h3, ↓reduceIte]; split_ifs <;> omega

/-- Exact `r = 3 + loop` weight vector for fixed `rB, rC, rD : Fin 262144` and `s : Fin 16`. -/
private def wR3LExact (rB rC rD : Fin 262144) (s : Fin 16) : ℝ :=
  let i1 : ℕ := s.val % 2
  let i2 : ℕ := (s.val / 2) % 2
  let i3 : ℕ := (s.val / 4) % 2
  let i4 : ℕ := (s.val / 8) % 2
  (𝔼 ry : Fin 262144,
    flag ((if 262144 ≤ ry.val + rB.val then 1 else 0) = i1 ∧
          (if 262144 ≤ ry.val + rC.val then 1 else 0) = i2 ∧
          (if 262144 ≤ ry.val + rD.val then 1 else 0) = i3 ∧
          (if 131072 ≤ ry.val then 1 else 0) = i4)) +
  flag (s.val = 0) * (87 / 1024 : ℝ) +
  flag (i4 = 1 ∧ (if 131072 ≤ rB.val then 1 else 0) = i1 ∧
        (if 131072 ≤ rC.val then 1 else 0) = i2 ∧ (if 131072 ≤ rD.val then 1 else 0) = i3) * (87 / 1024 : ℝ) +
  flag ((rB.val = 0 ∧ s = 0) ∨ (rB.val ≠ 0 ∧ s = sEv1 rC rD rB.val)) * (87 / 1024 : ℝ) +
  flag ((rC.val = 0 ∧ s = 0) ∨ (rC.val ≠ 0 ∧ i2 = 1 ∧ (if rC.val ≤ rB.val then 1 else 0) = i1 ∧
        (if rC.val ≤ rD.val then 1 else 0) = i3 ∧ (if rC.val ≤ 131072 then 1 else 0) = i4)) * (87 / 1024 : ℝ) +
  flag ((rD.val = 0 ∧ s = 0) ∨ (rD.val ≠ 0 ∧ i3 = 1 ∧ (if rD.val ≤ rB.val then 1 else 0) = i1 ∧
        (if rD.val ≤ rC.val then 1 else 0) = i2 ∧ (if rD.val ≤ 131072 then 1 else 0) = i4)) * (87 / 1024 : ℝ)

private theorem wR3LExact_nonneg (rB rC rD : Fin 262144) (s : Fin 16) : 0 ≤ wR3LExact rB rC rD s := by
  unfold wR3LExact
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_) ?_
  · exact Finset.expect_nonneg fun _ _ => flag_nonneg _
  · exact mul_nonneg (flag_nonneg _) (by norm_num)
  · exact mul_nonneg (flag_nonneg _) (by norm_num)
  · exact mul_nonneg (flag_nonneg _) (by norm_num)
  · exact mul_nonneg (flag_nonneg _) (by norm_num)
  · exact mul_nonneg (flag_nonneg _) (by norm_num)

/-- Interval-widened `r = 3 + loop` weight vector over `rB ∈ [a0, a0 + 22272)` (`a0 + 22272 ≤ 262144`),
independent of `rB` and with exact sum `≤ 2155 / 1024`. -/
private def wR3LBox (a0 : ℕ) (rC rD : Fin 262144) (s : Fin 16) : ℝ :=
  let i1 : ℕ := s.val % 2
  let i2 : ℕ := (s.val / 2) % 2
  let i3 : ℕ := (s.val / 4) % 2
  let i4 : ℕ := (s.val / 8) % 2
  (𝔼 ry : Fin 262144,
    flag ((if i1 = 1 then 262144 ≤ ry.val + (a0 + 22272) else ry.val + a0 < 262144) ∧
          (if 262144 ≤ ry.val + rC.val then 1 else 0) = i2 ∧
          (if 262144 ≤ ry.val + rD.val then 1 else 0) = i3 ∧
          (if 131072 ≤ ry.val then 1 else 0) = i4)) +
  flag (s.val = 0) * (87 / 1024 : ℝ) +
  flag (i4 = 1 ∧ (if 131072 ≤ rC.val then 1 else 0) = i2 ∧ (if 131072 ≤ rD.val then 1 else 0) = i3) * (87 / 1024 : ℝ) +
  flag (s ∈ ({0, sEv1 rC rD 1, sEv1 rC rD (rC.val + 1), sEv1 rC rD (rD.val + 1), sEv1 rC rD 131073} : Finset (Fin 16))) * (87 / 1024 : ℝ) +
  flag ((rC.val = 0 ∧ s = 0) ∨ (rC.val ≠ 0 ∧ i2 = 1 ∧
        (if rC.val ≤ rD.val then 1 else 0) = i3 ∧ (if rC.val ≤ 131072 then 1 else 0) = i4)) * (87 / 1024 : ℝ) +
  flag ((rD.val = 0 ∧ s = 0) ∨ (rD.val ≠ 0 ∧ i3 = 1 ∧
        (if rD.val ≤ rC.val then 1 else 0) = i2 ∧ (if rD.val ≤ 131072 then 1 else 0) = i4)) * (87 / 1024 : ℝ)

private theorem wR3LBox_nonneg (a0 : ℕ) (rC rD : Fin 262144) (s : Fin 16) : 0 ≤ wR3LBox a0 rC rD s := by
  unfold wR3LBox
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_) ?_
  · exact Finset.expect_nonneg fun _ _ => flag_nonneg _
  · exact mul_nonneg (flag_nonneg _) (by norm_num)
  · exact mul_nonneg (flag_nonneg _) (by norm_num)
  · exact mul_nonneg (flag_nonneg _) (by norm_num)
  · exact mul_nonneg (flag_nonneg _) (by norm_num)
  · exact mul_nonneg (flag_nonneg _) (by norm_num)

private theorem wR3LExact_le_box {a0 : ℕ} (rB rC rD : Fin 262144)
    (hlo : a0 ≤ rB.val) (hhi : rB.val < a0 + 22272) (s : Fin 16) :
    wR3LExact rB rC rD s ≤ wR3LBox a0 rC rD s := by
  unfold wR3LExact wR3LBox
  refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ?_ le_rfl) ?_) ?_) ?_) ?_
  · refine Finset.expect_le_expect fun ry _ => monoFlag fun ⟨h1, h2, h3, h4⟩ => ⟨?_, h2, h3, h4⟩
    by_cases hi1 : s.val % 2 = 1
    · simp only [hi1, ↓reduceIte] at h1 ⊢
      have : 262144 ≤ ry.val + rB.val := by by_contra hc; simp [hc] at h1
      omega
    · have hi0 : s.val % 2 = 0 := by omega
      simp only [hi1, ↓reduceIte]
      rw [hi0] at h1
      have : ry.val + rB.val < 262144 := by by_contra hc; simp [show 262144 ≤ ry.val + rB.val by omega] at h1
      omega
  · exact mul_le_mul_of_nonneg_right (monoFlag fun ⟨h1, _, h3, h4⟩ => ⟨h1, h3, h4⟩) (by norm_num)
  · refine mul_le_mul_of_nonneg_right (monoFlag fun h => ?_) (by norm_num)
    rcases h with ⟨_, rfl⟩ | ⟨hB0, rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (sEv1_mem_four rC rD (by omega))
  · refine mul_le_mul_of_nonneg_right (monoFlag fun h => ?_) (by norm_num)
    rcases h with h0 | ⟨h1, h2, _, h4, h5⟩
    · exact Or.inl h0
    · exact Or.inr ⟨h1, h2, h4, h5⟩
  · refine mul_le_mul_of_nonneg_right (monoFlag fun h => ?_) (by norm_num)
    rcases h with h0 | ⟨h1, h2, _, h4, h5⟩
    · exact Or.inl h0
    · exact Or.inr ⟨h1, h2, h4, h5⟩

private theorem sum_wR3LBox_le {a0 : ℕ} (ha0 : a0 + 22272 ≤ 262144) (rC rD : Fin 262144) :
    (∑ s : Fin 16, wR3LBox a0 rC rD s) ≤ 2155 / 1024 := by
  unfold wR3LBox
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
  -- Term 1: `≤ 1 + 87 / 1024`
  have ht1 : (∑ s : Fin 16, 𝔼 ry : Fin 262144,
      flag ((if s.val % 2 = 1 then 262144 ≤ ry.val + (a0 + 22272) else ry.val + a0 < 262144) ∧
            (if 262144 ≤ ry.val + rC.val then 1 else 0) = (s.val / 2) % 2 ∧
            (if 262144 ≤ ry.val + rD.val then 1 else 0) = (s.val / 4) % 2 ∧
            (if 131072 ≤ ry.val then 1 else 0) = (s.val / 8) % 2)) = 1 + 87 / 1024 := by
    rw [← Finset.expect_sum_comm]
    have hpt : ∀ ry : Fin 262144,
        (∑ s : Fin 16, flag ((if s.val % 2 = 1 then 262144 ≤ ry.val + (a0 + 22272) else ry.val + a0 < 262144) ∧
            (if 262144 ≤ ry.val + rC.val then 1 else 0) = (s.val / 2) % 2 ∧
            (if 262144 ≤ ry.val + rD.val then 1 else 0) = (s.val / 4) % 2 ∧
            (if 131072 ≤ ry.val then 1 else 0) = (s.val / 8) % 2)) =
        1 + flag (262144 - (a0 + 22272) ≤ ry.val ∧ ry.val < 262144 - a0) := by
      intro ry
      let bbase : ℕ := 2 * (if 262144 ≤ ry.val + rC.val then 1 else 0) +
        4 * (if 262144 ≤ ry.val + rD.val then 1 else 0) + 8 * (if 131072 ≤ ry.val then 1 else 0)
      let s0 : Fin 16 := ⟨bbase, by dsimp only [bbase]; split_ifs <;> omega⟩
      let s1 : Fin 16 := ⟨bbase + 1, by dsimp only [bbase]; split_ifs <;> omega⟩
      have hne01 : s0 ≠ s1 := fun h => by have := congrArg Fin.val h; dsimp only [s0, s1] at this; omega
      have hsub : (∑ s : Fin 16, flag ((if s.val % 2 = 1 then 262144 ≤ ry.val + (a0 + 22272) else ry.val + a0 < 262144) ∧
            (if 262144 ≤ ry.val + rC.val then 1 else 0) = (s.val / 2) % 2 ∧
            (if 262144 ≤ ry.val + rD.val then 1 else 0) = (s.val / 4) % 2 ∧
            (if 131072 ≤ ry.val then 1 else 0) = (s.val / 8) % 2)) =
          flag (ry.val + a0 < 262144) + flag (262144 ≤ ry.val + (a0 + 22272)) := by
        rw [← Finset.sum_subset (Finset.subset_univ ({s0, s1} : Finset (Fin 16)))]
        · rw [Finset.sum_pair hne01]
          have hp0 : s0.val % 2 ≠ 1 ∧ (if 262144 ≤ ry.val + rC.val then 1 else 0) = (s0.val / 2) % 2 ∧
              (if 262144 ≤ ry.val + rD.val then 1 else 0) = (s0.val / 4) % 2 ∧
              (if 131072 ≤ ry.val then 1 else 0) = (s0.val / 8) % 2 := by
            dsimp only [s0, bbase]; split_ifs <;> omega
          have hp1 : s1.val % 2 = 1 ∧ (if 262144 ≤ ry.val + rC.val then 1 else 0) = (s1.val / 2) % 2 ∧
              (if 262144 ≤ ry.val + rD.val then 1 else 0) = (s1.val / 4) % 2 ∧
              (if 131072 ≤ ry.val then 1 else 0) = (s1.val / 8) % 2 := by
            dsimp only [s1, bbase]; split_ifs <;> omega
          congr 1
          · simp only [hp0.1, ↓reduceIte, ← hp0.2.1, ← hp0.2.2.1, ← hp0.2.2.2, and_true]
          · simp only [hp1.1, ↓reduceIte, ← hp1.2.1, ← hp1.2.2.1, ← hp1.2.2.2, and_true]
        · intro s _ hs
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
          have hfalse : ¬((if s.val % 2 = 1 then 262144 ≤ ry.val + (a0 + 22272) else ry.val + a0 < 262144) ∧
              (if 262144 ≤ ry.val + rC.val then 1 else 0) = (s.val / 2) % 2 ∧
              (if 262144 ≤ ry.val + rD.val then 1 else 0) = (s.val / 4) % 2 ∧
              (if 131072 ≤ ry.val then 1 else 0) = (s.val / 8) % 2) := by
            intro ⟨_, h2, h3, h4⟩
            have hsl := s.isLt
            by_cases hodd : s.val % 2 = 1
            · exact hs.2 (Fin.ext (by dsimp only [s1, bbase]; omega))
            · exact hs.1 (Fin.ext (by dsimp only [s0, bbase]; omega))
          exact flag_false hfalse
      rw [hsub]
      by_cases hA : ry.val + a0 < 262144 <;> by_cases hB : 262144 ≤ ry.val + (a0 + 22272)
      · have hAB : 262144 - (a0 + 22272) ≤ ry.val ∧ ry.val < 262144 - a0 := by omega
        rw [flag_true hA, flag_true hB, flag_true hAB]
      · have hAB : ¬(262144 - (a0 + 22272) ≤ ry.val ∧ ry.val < 262144 - a0) := by omega
        rw [flag_true hA, flag_false hB, flag_false hAB]
      · have hAB : ¬(262144 - (a0 + 22272) ≤ ry.val ∧ ry.val < 262144 - a0) := by omega
        rw [flag_false hA, flag_true hB, flag_false hAB]; ring
      · omega
    simp_rw [hpt]
    rw [Finset.expect_add_distrib, Fintype.expect_const]
    congr 1
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    have hcard : (∑ ry : Fin 262144, flag (262144 - (a0 + 22272) ≤ ry.val ∧ ry.val < 262144 - a0)) = 22272 := by
      have h1a : (∑ ry : Fin 262144, flag (262144 - (a0 + 22272) ≤ ry.val ∧ ry.val < 262144 - a0)) =
          ((Finset.univ.filter (fun ry : Fin 262144 => 262144 - (a0 + 22272) ≤ ry.val ∧ ry.val < 262144 - a0)).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun r _ => by unfold flag; split <;> simp
      rw [h1a]
      have h2a : (Finset.univ.filter (fun ry : Fin 262144 => 262144 - (a0 + 22272) ≤ ry.val ∧ ry.val < 262144 - a0)).card = 22272 := by
        have hbij : (Finset.univ.filter (fun ry : Fin 262144 => 262144 - (a0 + 22272) ≤ ry.val ∧ ry.val < 262144 - a0)) =
            (Finset.univ : Finset (Fin 22272)).image (fun k => ⟨262144 - (a0 + 22272) + k.val, by have := k.isLt; omega⟩) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun hr => ⟨⟨r.val - (262144 - (a0 + 22272)), by omega⟩, Fin.ext (by dsimp only; omega)⟩,
            fun ⟨k, hk⟩ => by have := congrArg Fin.val hk; dsimp only at this; have := k.isLt; omega⟩
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
          have := congrArg Fin.val h; dsimp only at this; omega)), Finset.card_univ, Fintype.card_fin]
      exact_mod_cast h2a
    rw [hcard]; norm_num
  -- Helper: counting flags on `Fin 16` where bits `(i2, i3, i4)` are fixed has sum `2`
  have hsum_bits234 : ∀ b2 b3 b4 : ℕ, b2 < 2 → b3 < 2 → b4 < 2 →
      (∑ s : Fin 16, flag ((s.val / 2) % 2 = b2 ∧ (s.val / 4) % 2 = b3 ∧ (s.val / 8) % 2 = b4)) = 2 := by
    intro b2 b3 b4 hb2 hb3 hb4
    let s0 : Fin 16 := ⟨2 * b2 + 4 * b3 + 8 * b4, by omega⟩
    let s1 : Fin 16 := ⟨1 + 2 * b2 + 4 * b3 + 8 * b4, by omega⟩
    rw [← Finset.sum_subset (Finset.subset_univ ({s0, s1} : Finset (Fin 16)))]
    · rw [Finset.sum_pair (fun h => by have := congrArg Fin.val h; dsimp only [s0, s1] at this; omega)]
      rw [flag_true (by dsimp only [s0]; omega), flag_true (by dsimp only [s1]; omega)]; norm_num
    · intro s _ hs
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
      refine flag_false fun ⟨h2, h3, h4⟩ => ?_
      have := s.isLt
      by_cases hodd : s.val % 2 = 0
      · exact hs.1 (Fin.ext (by dsimp only [s0]; omega))
      · exact hs.2 (Fin.ext (by dsimp only [s1]; omega))
  have ht2 : (∑ s : Fin 16, flag (s.val = 0)) = 1 := by
    rw [Finset.sum_eq_single (0 : Fin 16)]
    · exact flag_true rfl
    · intro s _ hs; exact flag_false (fun h => hs (Fin.ext h))
    · intro h; exact absurd (Finset.mem_univ _) h
  have ht3 : (∑ s : Fin 16, flag ((s.val / 8) % 2 = 1 ∧
      (if 131072 ≤ rC.val then 1 else 0) = (s.val / 2) % 2 ∧
      (if 131072 ≤ rD.val then 1 else 0) = (s.val / 4) % 2)) = 2 := by
    rw [← hsum_bits234 (if 131072 ≤ rC.val then 1 else 0) (if 131072 ≤ rD.val then 1 else 0) 1
      (by split_ifs <;> omega) (by split_ifs <;> omega) (by omega)]
    exact Finset.sum_congr rfl fun s _ => by
      congr 1; exact propext ⟨fun ⟨h4, h2, h3⟩ => ⟨h2.symm, h3.symm, h4⟩, fun ⟨h2, h3, h4⟩ => ⟨h4, h2.symm, h3.symm⟩⟩
  have ht4 : (∑ s : Fin 16, flag (s ∈ ({0, sEv1 rC rD 1, sEv1 rC rD (rC.val + 1), sEv1 rC rD (rD.val + 1), sEv1 rC rD 131073} : Finset (Fin 16)))) ≤ 5 := by
    set S1 : Finset (Fin 16) := {0, sEv1 rC rD 1, sEv1 rC rD (rC.val + 1), sEv1 rC rD (rD.val + 1), sEv1 rC rD 131073}
    have h1 : (∑ s : Fin 16, flag (s ∈ S1)) = (S1.card : ℝ) := by
      rw [← Finset.sum_subset (Finset.subset_univ S1)]
      · rw [Finset.sum_congr rfl (fun s hs => flag_true hs), Finset.sum_const, nsmul_eq_mul, mul_one]
      · intro s _ hs; exact flag_false hs
    rw [h1]
    have hcard : S1.card ≤ 5 := by
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      exact (Finset.card_insert_le _ _).trans (by simp)
    exact_mod_cast hcard
  have ht5 : (∑ s : Fin 16, flag ((rC.val = 0 ∧ s = 0) ∨ (rC.val ≠ 0 ∧ (s.val / 2) % 2 = 1 ∧
      (if rC.val ≤ rD.val then 1 else 0) = (s.val / 4) % 2 ∧
      (if rC.val ≤ 131072 then 1 else 0) = (s.val / 8) % 2))) ≤ 2 := by
    by_cases hC0 : rC.val = 0
    · have h1 : (∑ s : Fin 16, flag ((rC.val = 0 ∧ s = 0) ∨ (rC.val ≠ 0 ∧ (s.val / 2) % 2 = 1 ∧
          (if rC.val ≤ rD.val then 1 else 0) = (s.val / 4) % 2 ∧
          (if rC.val ≤ 131072 then 1 else 0) = (s.val / 8) % 2))) = 1 := by
        rw [Finset.sum_eq_single (0 : Fin 16)]
        · exact flag_true (Or.inl ⟨hC0, rfl⟩)
        · intro s _ hs; exact flag_false (by simp [hC0, hs])
        · intro h; exact absurd (Finset.mem_univ _) h
      linarith
    · refine le_of_eq ?_
      rw [← hsum_bits234 1 (if rC.val ≤ rD.val then 1 else 0) (if rC.val ≤ 131072 then 1 else 0)
        (by omega) (by split_ifs <;> omega) (by split_ifs <;> omega)]
      exact Finset.sum_congr rfl fun s _ => by
        congr 1; simp only [hC0, false_and, false_or, ne_eq, not_false_eq_true, true_and]
        exact propext ⟨fun ⟨h2, h3, h4⟩ => ⟨h2, h3.symm, h4.symm⟩, fun ⟨h2, h3, h4⟩ => ⟨h2, h3.symm, h4.symm⟩⟩
  have ht6 : (∑ s : Fin 16, flag ((rD.val = 0 ∧ s = 0) ∨ (rD.val ≠ 0 ∧ (s.val / 4) % 2 = 1 ∧
      (if rD.val ≤ rC.val then 1 else 0) = (s.val / 2) % 2 ∧
      (if rD.val ≤ 131072 then 1 else 0) = (s.val / 8) % 2))) ≤ 2 := by
    by_cases hD0 : rD.val = 0
    · have h1 : (∑ s : Fin 16, flag ((rD.val = 0 ∧ s = 0) ∨ (rD.val ≠ 0 ∧ (s.val / 4) % 2 = 1 ∧
          (if rD.val ≤ rC.val then 1 else 0) = (s.val / 2) % 2 ∧
          (if rD.val ≤ 131072 then 1 else 0) = (s.val / 8) % 2))) = 1 := by
        rw [Finset.sum_eq_single (0 : Fin 16)]
        · exact flag_true (Or.inl ⟨hD0, rfl⟩)
        · intro s _ hs; exact flag_false (by simp [hD0, hs])
        · intro h; exact absurd (Finset.mem_univ _) h
      linarith
    · refine le_of_eq ?_
      rw [← hsum_bits234 (if rD.val ≤ rC.val then 1 else 0) 1 (if rD.val ≤ 131072 then 1 else 0)
        (by split_ifs <;> omega) (by omega) (by split_ifs <;> omega)]
      exact Finset.sum_congr rfl fun s _ => by
        congr 1; simp only [hD0, false_and, false_or, ne_eq, not_false_eq_true, true_and]
        exact propext ⟨fun ⟨h3, h2, h4⟩ => ⟨h2.symm, h3, h4.symm⟩, fun ⟨h2, h3, h4⟩ => ⟨h3, h2.symm, h4.symm⟩⟩
  rw [ht1, ht2, ht3]
  nlinarith

set_option maxHeartbeats 800000 in
/-- `r = 3 + loop`: `s = {(a, b), (a, c), (a, d), (a, a)}` with `d < c < b < a`. -/
theorem branch_r3_loop {ρ : Type} [Fintype ρ] [Nonempty ρ]
    (v : Exposure.Trace ρ) (a b c d : ℕ) (hba : b < a) (hcb : c < b) (hdc : d < c) (w : Finset Op)
    (hw : orderedEdges w) (he : ∀ p ∈ w, p.1 < a)
    (ha : Seam.ready v a) (hb : Seam.ready v b) :
    (𝔼 R, 𝔼 z, flag (v.ok R z a ∧
      edgesum {(a, b), (a, c), (a, d), (a, a)} (v.get R z) ∈ Grouped.targets w (v.get R z))) ≤
      2 ^ 20 * Real.sqrt ((Real.sqrt (1 / 2)) ^ (5516 - w.card) * (Real.sqrt 40) ^ 394) := by
  have habc : (a, b) ≠ (a, c) := fun h => by have := congrArg Prod.snd h; omega
  have habd : (a, b) ≠ (a, d) := fun h => by have := congrArg Prod.snd h; omega
  have haba : (a, b) ≠ (a, a) := fun h => by have := congrArg Prod.snd h; omega
  have hacd : (a, c) ≠ (a, d) := fun h => by have := congrArg Prod.snd h; omega
  have haca : (a, c) ≠ (a, a) := fun h => by have := congrArg Prod.snd h; omega
  have hada : (a, d) ≠ (a, a) := fun h => by have := congrArg Prod.snd h; omega
  let P : RingTape → ρ → Space → Prop := fun R z xa =>
    label xa (v.get R z b) + label xa (v.get R z c) + label xa (v.get R z d) + label xa xa ∈
      Grouped.targets w (v.get R z)
  let cov (xb xc xd : Space) (i : Suffix) (ya : Word) (z0 : Fin 7 × Bool → ZMod 2) : Prop :=
    let uy := qHalf ya; let ry := (rHalf ya).val
    let qB := qHalf (xb i); let rB := rHalf (xb i)
    let qC := qHalf (xc i); let rC := rHalf (xc i)
    let qD := qHalf (xd i); let rD := rHalf (xd i)
    let s0 : Fin 16 := ⟨(if 262144 ≤ ry + rB.val then 1 else 0) +
      2 * (if 262144 ≤ ry + rC.val then 1 else 0) +
      4 * (if 262144 ≤ ry + rD.val then 1 else 0) +
      8 * (if 131072 ≤ ry then 1 else 0), by split_ifs <;> omega⟩
    let s3 : Fin 16 := ⟨(if 131072 ≤ rB.val then 1 else 0) +
      2 * (if 131072 ≤ rC.val then 1 else 0) +
      4 * (if 131072 ≤ rD.val then 1 else 0) + 8, by split_ifs <;> omega⟩
    let sftB : Fin 16384 := if ry + rB.val < 262144 then 0 else 1
    let sB : Fin 16 := if rB.val = 0 then 0 else sEv1 rC rD rB.val
    let sftC : Fin 16384 := if ry + rC.val < 262144 then 0 else 1
    let sC : Fin 16 := if rC.val = 0 then 0 else
      ⟨(if rC.val ≤ rB.val then 1 else 0) + 2 + 4 * (if rC.val ≤ rD.val then 1 else 0) +
       8 * (if rC.val ≤ 131072 then 1 else 0), by split_ifs <;> omega⟩
    let sftD : Fin 16384 := if ry + rD.val < 262144 then 0 else 1
    let sD : Fin 16 := if rD.val = 0 then 0 else
      ⟨(if rD.val ≤ rB.val then 1 else 0) + 2 * (if rD.val ≤ rC.val then 1 else 0) + 4 +
       8 * (if rD.val ≤ 131072 then 1 else 0), by split_ifs <;> omega⟩
    (z0 = tagR3LFin qB qC qD uy s0) ∨
    (239872 ≤ ry ∧ z0 = tagR3LFin qB qC qD (uy + 1) 0) ∨
    (108800 ≤ ry ∧ ry < 131072 ∧ z0 = tagR3LFin qB qC qD uy s3) ∨
    (239872 ≤ (ry + rB.val) % 262144 ∧ z0 = tagR3LFin qB qC qD (uy + (if rB.val = 0 then 1 else sftB)) sB) ∨
    (239872 ≤ (ry + rC.val) % 262144 ∧ z0 = tagR3LFin qB qC qD (uy + (if rC.val = 0 then 1 else sftC)) sC) ∨
    (239872 ≤ (ry + rD.val) % 262144 ∧ z0 = tagR3LFin qB qC qD (uy + (if rD.val = 0 then 1 else sftD)) sD)
  let Q : RingTape → ρ → Space → Prop := fun R z ya =>
    ∃ m ∈ Grouped.targets w (v.get R z), ∀ i : Suffix,
      cov (v.get R z b) (v.get R z c) (v.get R z d) i (ya i) (flatMarks m i)
  let Zword (xb xc xd : Word) : ℝ :=
    ∑ sa : Fin 16, ∑ sb : Fin 16,
      wR3LExact (rHalf xb) (rHalf xc) (rHalf xd) sa *
      wR3LExact (rHalf xb) (rHalf xc) (rHalf xd) sb *
      CR3LFixed (qHalf xb) (qHalf xc) (qHalf xd) sa sb
  let Zbox (qB qC qD : Fin 16384) (a0 : ℕ) (rC rD : Fin 262144) : ℝ :=
    ∑ sa : Fin 16, ∑ sb : Fin 16,
      wR3LBox a0 rC rD sa * wR3LBox a0 rC rD sb * CR3LFixed qB qC qD sa sb
  let Zwid (yb xc xd : Word) : ℝ :=
    let qB' := qHalf yb; let rB' := (rHalf yb).val
    if rB' < 239872 then Zbox qB' (qHalf xc) (qHalf xd) rB' (rHalf xc) (rHalf xd)
    else Zbox qB' (qHalf xc) (qHalf xd) 239872 (rHalf xc) (rHalf xd) +
         Zbox (qB' + 1) (qHalf xc) (qHalf xd) 0 (rHalf xc) (rHalf xd)
  let Ψ : RingTape → ρ → Space → ℝ := fun R z xb =>
    ∏ i : Suffix, Real.sqrt (Zword (xb i) (v.get R z c i) (v.get R z d i))
  let Ψwid : RingTape → ρ → Space → ℝ := fun R z yb =>
    ∏ i : Suffix, Real.sqrt (Zwid (yb i) (v.get R z c i) (v.get R z d i))
  have hZbox_nn : ∀ qB qC qD a0 rC rD, 0 ≤ Zbox qB qC qD a0 rC rD := fun _ _ _ _ _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (wR3LBox_nonneg _ _ _ _) (wR3LBox_nonneg _ _ _ _)) (CR3LFixed_nonneg _ _ _ _ _)
  have hrew : ∀ R z,
      flag (v.ok R z a ∧ edgesum {(a, b), (a, c), (a, d), (a, a)} (v.get R z) ∈ Grouped.targets w (v.get R z)) =
      flag (v.ok R z a ∧ P R z (v.get R z a)) := fun R z => by
    have hsum : edgesum {(a, b), (a, c), (a, d), (a, a)} (v.get R z) =
        label (v.get R z a) (v.get R z b) + label (v.get R z a) (v.get R z c) +
          label (v.get R z a) (v.get R z d) + label (v.get R z a) (v.get R z a) := by
      unfold edgesum
      rw [Finset.sum_insert (by simp [habc, habd, haba]),
          Finset.sum_insert (by simp [hacd, haca]),
          Finset.sum_insert (by simp [hada]),
          Finset.sum_singleton, add_assoc, add_assoc]
    simp only [P, hsum]
  simp_rw [hrew]
  refine blur_cs_double_gen v a b hba ha hb P Q ?_ ?_ Ψ Ψwid
    (fun _ _ _ => Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
    (fun _ _ _ => Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
    (fun R z z' xb hlt => by simp only [Ψ, hlt c hcb, hlt d (lt_trans hdc hcb)])
    ?_ (by positivity) (by positivity) ?_ ?_
  · -- `hmeas`
    intro R z z' xa hlt hp
    unfold P at hp ⊢
    rw [← Grouped.same w a hw he _ _ hlt, ← hlt b hba, ← hlt c (lt_trans hcb hba),
        ← hlt d (lt_trans (lt_trans hdc hcb) hba)]
    exact hp
  · -- `hwid`: `P R z xa → ∀ off, Q R z (xa + widen off)`
    intro R z xa hp off
    refine ⟨label xa (v.get R z b) + label xa (v.get R z c) + label xa (v.get R z d) + label xa xa, hp, fun i => ?_⟩
    set ya := xa + widen off
    set δ := (off i).val
    have hδ : δ < 22272 := (off i).isLt
    set uy := qHalf (ya i); set ry := (rHalf (ya i)).val
    set qB := qHalf (v.get R z b i); set rB := rHalf (v.get R z b i)
    set qC := qHalf (v.get R z c i); set rC := rHalf (v.get R z c i)
    set qD := qHalf (v.get R z d i); set rD := rHalf (v.get R z d i)
    have hry : ry < 262144 := (rHalf (ya i)).isLt
    have hrB : rB.val < 262144 := rB.isLt
    have hrC : rC.val < 262144 := rC.isLt
    have hrD : rD.val < 262144 := rD.isLt
    have hflat : flatMarks (label xa (v.get R z b) + label xa (v.get R z c) + label xa (v.get R z d) + label xa xa) i =
        fun p =>
          wordTag (qWord (Rectangle.pair ya (v.get R z b) i + δ)) p.1 p.2 +
          wordTag (qWord (Rectangle.pair ya (v.get R z c) i + δ)) p.1 p.2 +
          wordTag (qWord (Rectangle.pair ya (v.get R z d) i + δ)) p.1 p.2 +
          wordTag (qWord (Rectangle.pair ya ya i + (2 * δ : ℕ))) p.1 p.2 := by
      funext p
      change Rectangle.tag (Rectangle.pair xa (v.get R z b) i) p.1 p.2 +
             Rectangle.tag (Rectangle.pair xa (v.get R z c) i) p.1 p.2 +
             Rectangle.tag (Rectangle.pair xa (v.get R z d) i) p.1 p.2 +
             Rectangle.tag (Rectangle.pair xa xa i) p.1 p.2 = _
      rw [tag_congr (pair_sub_widen xa (v.get R z b) off i),
          tag_congr (pair_sub_widen xa (v.get R z c) off i),
          tag_congr (pair_sub_widen xa (v.get R z d) off i),
          tag_congr (pair_loop_sub_widen xa off i),
          tag_eq_wordTag, tag_eq_wordTag, tag_eq_wordTag, tag_eq_wordTag]
      push_cast; rfl
    rw [hflat]
    have hqr1 := pair_qr_from_half (ya i) (v.get R z b i)
    have hqr2 := pair_qr_from_half (ya i) (v.get R z c i)
    have hqr3 := pair_qr_from_half (ya i) (v.get R z d i)
    have hqr4 := pair_loop_qr_from_half (ya i)
    set T0 : ℕ := 262144 - (ry + rB.val) % 262144
    set T1 : ℕ := 262144 - (ry + rC.val) % 262144
    set T2 : ℕ := 262144 - (ry + rD.val) % 262144
    set T3 : ℕ := 131072 - ry % 131072
    have hq1 : qWord (Rectangle.pair ya (v.get R z b) i + δ) =
        uy + qB + (if 262144 ≤ ry + rB.val then 1 else 0) + (if T0 ≤ δ then 1 else 0) := by
      rw [qWord_add_small_eq' _ (by omega)]; simp only [Rectangle.pair, hqr1.1, hqr1.2, T0, uy, ry, qB, rB]
    have hq2 : qWord (Rectangle.pair ya (v.get R z c) i + δ) =
        uy + qC + (if 262144 ≤ ry + rC.val then 1 else 0) + (if T1 ≤ δ then 1 else 0) := by
      rw [qWord_add_small_eq' _ (by omega)]; simp only [Rectangle.pair, hqr2.1, hqr2.2, T1, uy, ry, qC, rC]
    have hq3 : qWord (Rectangle.pair ya (v.get R z d) i + δ) =
        uy + qD + (if 262144 ≤ ry + rD.val then 1 else 0) + (if T2 ≤ δ then 1 else 0) := by
      rw [qWord_add_small_eq' _ (by omega)]; simp only [Rectangle.pair, hqr3.1, hqr3.2, T2, uy, ry, qD, rD]
    have hq4 : qWord (Rectangle.pair ya ya i + (2 * δ : ℕ)) =
        2 * uy + (if 131072 ≤ ry then 1 else 0) + (if T3 ≤ δ then 1 else 0) := by
      rw [qWord_add_small_eq' _ (by omega)]; simp only [Rectangle.pair, hqr4.1, hqr4.2, uy, ry]
      have hiff : (262144 - (2 * (rHalf (ya i)).val) % 262144 ≤ 2 * δ) ↔ (T3 ≤ δ) := by dsimp only [T3, ry]; omega
      simp only [hiff]
    rw [hq1, hq2, hq3, hq4]
    have hbits4 : ∀ b0 b1 b2 b3 : ℕ, b0 < 2 → b1 < 2 → b2 < 2 → b3 < 2 →
        (b0 + 2 * b1 + 4 * b2 + 8 * b3) % 2 = b0 ∧
        ((b0 + 2 * b1 + 4 * b2 + 8 * b3) / 2) % 2 = b1 ∧
        ((b0 + 2 * b1 + 4 * b2 + 8 * b3) / 4) % 2 = b2 ∧
        ((b0 + 2 * b1 + 4 * b2 + 8 * b3) / 8) % 2 = b3 := fun _ _ _ _ _ _ _ _ => by omega
    let T : Fin 4 → ℕ := ![T0, T1, T2, T3]
    rcases monotone_jump_cover T hδ with hno | ⟨j0, hTj0, hiff⟩
    · left
      have h0 : ¬(T0 ≤ δ) := by have := hno 0; change δ < T0 at this; omega
      have h1 : ¬(T1 ≤ δ) := by have := hno 1; change δ < T1 at this; omega
      have h2 : ¬(T2 ≤ δ) := by have := hno 2; change δ < T2 at this; omega
      have h3 : ¬(T3 ≤ δ) := by have := hno 3; change δ < T3 at this; omega
      simp only [h0, h1, h2, h3, ↓reduceIte, add_zero]
      change _ = tagR3LFin qB qC qD uy ⟨(if 262144 ≤ ry + rB.val then 1 else 0) +
        2 * (if 262144 ≤ ry + rC.val then 1 else 0) +
        4 * (if 262144 ≤ ry + rD.val then 1 else 0) +
        8 * (if 131072 ≤ ry then 1 else 0), _⟩
      unfold tagR3LFin; funext p
      obtain ⟨hb0, hb1, hb2, hb3⟩ := hbits4
        (if 262144 ≤ ry + rB.val then 1 else 0) (if 262144 ≤ ry + rC.val then 1 else 0)
        (if 262144 ≤ ry + rD.val then 1 else 0) (if 131072 ≤ ry then 1 else 0)
        (by split_ifs <;> decide) (by split_ifs <;> decide) (by split_ifs <;> decide) (by split_ifs <;> decide)
      have hf0 : (⟨if 262144 ≤ ry + rB.val then 1 else 0, by split_ifs <;> decide⟩ : Fin 16384) =
          if 262144 ≤ ry + rB.val then 1 else 0 := by split_ifs <;> rfl
      have hf1 : (⟨if 262144 ≤ ry + rC.val then 1 else 0, by split_ifs <;> decide⟩ : Fin 16384) =
          if 262144 ≤ ry + rC.val then 1 else 0 := by split_ifs <;> rfl
      have hf2 : (⟨if 262144 ≤ ry + rD.val then 1 else 0, by split_ifs <;> decide⟩ : Fin 16384) =
          if 262144 ≤ ry + rD.val then 1 else 0 := by split_ifs <;> rfl
      have hf3 : (⟨if 131072 ≤ ry then 1 else 0, by split_ifs <;> decide⟩ : Fin 16384) =
          if 131072 ≤ ry then 1 else 0 := by split_ifs <;> rfl
      simp only [hb0, hb1, hb2, hb3, hf0, hf1, hf2, hf3]
    · have h0 : (T0 ≤ δ) ↔ (T0 ≤ T j0) := hiff 0
      have h1 : (T1 ≤ δ) ↔ (T1 ≤ T j0) := hiff 1
      have h2 : (T2 ≤ δ) ↔ (T2 ≤ T j0) := hiff 2
      have h3 : (T3 ≤ δ) ↔ (T3 ≤ T j0) := hiff 3
      simp only [h0, h1, h2, h3]
      have hcongr4 : ∀ (p : Fin 7 × Bool) (a1 a2 b1 b2 c1 c2 d1 d2 : Fin 16384),
          a1 = a2 → b1 = b2 → c1 = c2 → d1 = d2 →
          wordTag a1 p.1 p.2 + wordTag b1 p.1 p.2 + wordTag c1 p.1 p.2 + wordTag d1 p.1 p.2 =
          wordTag a2 p.1 p.2 + wordTag b2 p.1 p.2 + wordTag c2 p.1 p.2 + wordTag d2 p.1 p.2 :=
        fun _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 => by rw [h1, h2, h3, h4]
      fin_cases j0
      · -- `j0 = 0` (`T0 < 22272`)
        change T0 < 22272 at hTj0
        right; right; right; left
        have hmodB : 239872 ≤ (ry + rB.val) % 262144 := by dsimp only [T0] at hTj0; omega
        refine ⟨hmodB, ?_⟩
        by_cases hB0 : rB.val = 0
        · conv_rhs => simp only [show (rHalf (v.get R z b i)).val = rB.val from rfl, hB0, ↓reduceIte]
          have hry2 : 239872 ≤ ry := by dsimp only [T0] at hTj0; omega
          have hc1 : (if 262144 ≤ ry + rB.val then (1 : Fin 16384) else 0) + (if T0 ≤ T0 then 1 else 0) = 1 := by
            simp [hB0, show ¬(262144 ≤ ry) by omega]
          have hc2 : (if 262144 ≤ ry + rC.val then (1 : Fin 16384) else 0) + (if T1 ≤ T0 then 1 else 0) = 1 := by
            simp only [T0, T1, hB0]; exact carry_top0 ry rC.val hry hrC hry2
          have hc3 : (if 262144 ≤ ry + rD.val then (1 : Fin 16384) else 0) + (if T2 ≤ T0 then 1 else 0) = 1 := by
            simp only [T0, T2, hB0]; exact carry_top0 ry rD.val hry hrD hry2
          have hc4 : (if 131072 ≤ ry then (1 : Fin 16384) else 0) + (if T3 ≤ T0 then 1 else 0) = 2 := by
            simp only [T0, T3, hB0]; exact carry_top0_loop ry hry hry2
          change (fun p : Fin 7 × Bool =>
            wordTag (uy + qB + (if 262144 ≤ ry + rB.val then 1 else 0) + (if T0 ≤ T0 then 1 else 0)) p.1 p.2 +
            wordTag (uy + qC + (if 262144 ≤ ry + rC.val then 1 else 0) + (if T1 ≤ T0 then 1 else 0)) p.1 p.2 +
            wordTag (uy + qD + (if 262144 ≤ ry + rD.val then 1 else 0) + (if T2 ≤ T0 then 1 else 0)) p.1 p.2 +
            wordTag (2 * uy + (if 131072 ≤ ry then 1 else 0) + (if T3 ≤ T0 then 1 else 0)) p.1 p.2) =
            tagR3LFin qB qC qD (uy + 1) 0
          unfold tagR3LFin; funext p
          simp only [Fin.val_zero, Nat.zero_mod, Nat.zero_div, show (⟨0, by decide⟩ : Fin 16384) = 0 from rfl, add_zero]
          rw [add_assoc (uy + qB), hc1, add_assoc (uy + qC), hc2, add_assoc (uy + qD), hc3, add_assoc (2 * uy), hc4]
          exact hcongr4 p _ _ _ _ _ _ _ _ (by ring) (by ring) (by ring) (by ring)
        · conv_rhs => simp only [show (rHalf (v.get R z b i)).val = rB.val from rfl, hB0, ↓reduceIte]
          set sft : Fin 16384 := if ry + rB.val < 262144 then 0 else 1
          have hc1 : (if 262144 ≤ ry + rB.val then (1 : Fin 16384) else 0) + (if T0 ≤ T0 then 1 else 0) = sft + 1 :=
            carry_ev_self ry rB.val hry hrB
          have hc2 : (if 262144 ≤ ry + rC.val then (1 : Fin 16384) else 0) + (if T1 ≤ T0 then 1 else 0) =
              sft + (if rB.val ≤ rC.val then 1 else 0) := carry_ev_other ry rB.val rC.val hry hrB hrC hTj0 hB0
          have hc3 : (if 262144 ≤ ry + rD.val then (1 : Fin 16384) else 0) + (if T2 ≤ T0 then 1 else 0) =
              sft + (if rB.val ≤ rD.val then 1 else 0) := carry_ev_other ry rB.val rD.val hry hrB hrD hTj0 hB0
          have hc4 : (if 131072 ≤ ry then (1 : Fin 16384) else 0) + (if T3 ≤ T0 then 1 else 0) =
              2 * sft + (if rB.val ≤ 131072 then 1 else 0) := carry_ev_loop_r3 ry rB.val hry hrB hTj0 hB0
          change (fun p : Fin 7 × Bool =>
            wordTag (uy + qB + (if 262144 ≤ ry + rB.val then 1 else 0) + (if T0 ≤ T0 then 1 else 0)) p.1 p.2 +
            wordTag (uy + qC + (if 262144 ≤ ry + rC.val then 1 else 0) + (if T1 ≤ T0 then 1 else 0)) p.1 p.2 +
            wordTag (uy + qD + (if 262144 ≤ ry + rD.val then 1 else 0) + (if T2 ≤ T0 then 1 else 0)) p.1 p.2 +
            wordTag (2 * uy + (if 131072 ≤ ry then 1 else 0) + (if T3 ≤ T0 then 1 else 0)) p.1 p.2) =
            tagR3LFin qB qC qD (uy + sft) (sEv1 rC rD rB.val)
          unfold tagR3LFin sEv1; funext p
          obtain ⟨hb0, hb1, hb2, hb3⟩ := hbits4 1 (if rB.val ≤ rC.val then 1 else 0)
            (if rB.val ≤ rD.val then 1 else 0) (if rB.val ≤ 131072 then 1 else 0)
            (by decide) (by split_ifs <;> decide) (by split_ifs <;> decide) (by split_ifs <;> decide)
          have hf1 : (⟨if rB.val ≤ rC.val then 1 else 0, by split_ifs <;> decide⟩ : Fin 16384) =
              if rB.val ≤ rC.val then 1 else 0 := by split_ifs <;> rfl
          have hf2 : (⟨if rB.val ≤ rD.val then 1 else 0, by split_ifs <;> decide⟩ : Fin 16384) =
              if rB.val ≤ rD.val then 1 else 0 := by split_ifs <;> rfl
          have hf3 : (⟨if rB.val ≤ 131072 then 1 else 0, by split_ifs <;> decide⟩ : Fin 16384) =
              if rB.val ≤ 131072 then 1 else 0 := by split_ifs <;> rfl
          rw [add_assoc (uy + qB), hc1, add_assoc (uy + qC), hc2, add_assoc (uy + qD), hc3, add_assoc (2 * uy), hc4]
          simp only [hb0, hb1, hb2, hb3, hf1, hf2, hf3, show (⟨1, by decide⟩ : Fin 16384) = 1 from rfl]
          exact hcongr4 p _ _ _ _ _ _ _ _ (by ring) (by ring) (by ring) (by ring)
      · -- `j0 = 1` (`T1 < 22272`)
        change T1 < 22272 at hTj0
        right; right; right; right; left
        have hmodC : 239872 ≤ (ry + rC.val) % 262144 := by dsimp only [T1] at hTj0; omega
        refine ⟨hmodC, ?_⟩
        by_cases hC0 : rC.val = 0
        · conv_rhs => simp only [show (rHalf (v.get R z c i)).val = rC.val from rfl, hC0, ↓reduceIte]
          have hry2 : 239872 ≤ ry := by dsimp only [T1] at hTj0; omega
          have hc1 : (if 262144 ≤ ry + rB.val then (1 : Fin 16384) else 0) + (if T0 ≤ T1 then 1 else 0) = 1 := by
            simp only [T0, T1, hC0]; exact carry_top0 ry rB.val hry hrB hry2
          have hc2 : (if 262144 ≤ ry + rC.val then (1 : Fin 16384) else 0) + (if T1 ≤ T1 then 1 else 0) = 1 := by
            simp [hC0, show ¬(262144 ≤ ry) by omega]
          have hc3 : (if 262144 ≤ ry + rD.val then (1 : Fin 16384) else 0) + (if T2 ≤ T1 then 1 else 0) = 1 := by
            simp only [T1, T2, hC0]; exact carry_top0 ry rD.val hry hrD hry2
          have hc4 : (if 131072 ≤ ry then (1 : Fin 16384) else 0) + (if T3 ≤ T1 then 1 else 0) = 2 := by
            simp only [T1, T3, hC0]; exact carry_top0_loop ry hry hry2
          change (fun p : Fin 7 × Bool =>
            wordTag (uy + qB + (if 262144 ≤ ry + rB.val then 1 else 0) + (if T0 ≤ T1 then 1 else 0)) p.1 p.2 +
            wordTag (uy + qC + (if 262144 ≤ ry + rC.val then 1 else 0) + (if T1 ≤ T1 then 1 else 0)) p.1 p.2 +
            wordTag (uy + qD + (if 262144 ≤ ry + rD.val then 1 else 0) + (if T2 ≤ T1 then 1 else 0)) p.1 p.2 +
            wordTag (2 * uy + (if 131072 ≤ ry then 1 else 0) + (if T3 ≤ T1 then 1 else 0)) p.1 p.2) =
            tagR3LFin qB qC qD (uy + 1) 0
          unfold tagR3LFin; funext p
          simp only [Fin.val_zero, Nat.zero_mod, Nat.zero_div, show (⟨0, by decide⟩ : Fin 16384) = 0 from rfl, add_zero]
          rw [add_assoc (uy + qB), hc1, add_assoc (uy + qC), hc2, add_assoc (uy + qD), hc3, add_assoc (2 * uy), hc4]
          exact hcongr4 p _ _ _ _ _ _ _ _ (by ring) (by ring) (by ring) (by ring)
        · conv_rhs => simp only [show (rHalf (v.get R z c i)).val = rC.val from rfl, hC0, ↓reduceIte]
          set sft : Fin 16384 := if ry + rC.val < 262144 then 0 else 1
          have hc1 : (if 262144 ≤ ry + rB.val then (1 : Fin 16384) else 0) + (if T0 ≤ T1 then 1 else 0) =
              sft + (if rC.val ≤ rB.val then 1 else 0) := carry_ev_other ry rC.val rB.val hry hrC hrB hTj0 hC0
          have hc2 : (if 262144 ≤ ry + rC.val then (1 : Fin 16384) else 0) + (if T1 ≤ T1 then 1 else 0) = sft + 1 :=
            carry_ev_self ry rC.val hry hrC
          have hc3 : (if 262144 ≤ ry + rD.val then (1 : Fin 16384) else 0) + (if T2 ≤ T1 then 1 else 0) =
              sft + (if rC.val ≤ rD.val then 1 else 0) := carry_ev_other ry rC.val rD.val hry hrC hrD hTj0 hC0
          have hc4 : (if 131072 ≤ ry then (1 : Fin 16384) else 0) + (if T3 ≤ T1 then 1 else 0) =
              2 * sft + (if rC.val ≤ 131072 then 1 else 0) := carry_ev_loop_r3 ry rC.val hry hrC hTj0 hC0
          change (fun p : Fin 7 × Bool =>
            wordTag (uy + qB + (if 262144 ≤ ry + rB.val then 1 else 0) + (if T0 ≤ T1 then 1 else 0)) p.1 p.2 +
            wordTag (uy + qC + (if 262144 ≤ ry + rC.val then 1 else 0) + (if T1 ≤ T1 then 1 else 0)) p.1 p.2 +
            wordTag (uy + qD + (if 262144 ≤ ry + rD.val then 1 else 0) + (if T2 ≤ T1 then 1 else 0)) p.1 p.2 +
            wordTag (2 * uy + (if 131072 ≤ ry then 1 else 0) + (if T3 ≤ T1 then 1 else 0)) p.1 p.2) =
            tagR3LFin qB qC qD (uy + sft) ⟨(if rC.val ≤ rB.val then 1 else 0) + 2 +
              4 * (if rC.val ≤ rD.val then 1 else 0) + 8 * (if rC.val ≤ 131072 then 1 else 0), _⟩
          unfold tagR3LFin; funext p
          obtain ⟨hb0, hb1, hb2, hb3⟩ := hbits4 (if rC.val ≤ rB.val then 1 else 0) 1
            (if rC.val ≤ rD.val then 1 else 0) (if rC.val ≤ 131072 then 1 else 0)
            (by split_ifs <;> decide) (by decide) (by split_ifs <;> decide) (by split_ifs <;> decide)
          simp only [mul_one] at hb0 hb1 hb2 hb3
          have hf0 : (⟨if rC.val ≤ rB.val then 1 else 0, by split_ifs <;> decide⟩ : Fin 16384) =
              if rC.val ≤ rB.val then 1 else 0 := by split_ifs <;> rfl
          have hf2 : (⟨if rC.val ≤ rD.val then 1 else 0, by split_ifs <;> decide⟩ : Fin 16384) =
              if rC.val ≤ rD.val then 1 else 0 := by split_ifs <;> rfl
          have hf3 : (⟨if rC.val ≤ 131072 then 1 else 0, by split_ifs <;> decide⟩ : Fin 16384) =
              if rC.val ≤ 131072 then 1 else 0 := by split_ifs <;> rfl
          rw [add_assoc (uy + qB), hc1, add_assoc (uy + qC), hc2, add_assoc (uy + qD), hc3, add_assoc (2 * uy), hc4]
          simp only [hb0, hb1, hb2, hb3, hf0, hf2, hf3, show (⟨1, by decide⟩ : Fin 16384) = 1 from rfl]
          exact hcongr4 p _ _ _ _ _ _ _ _ (by ring) (by ring) (by ring) (by ring)
      · -- `j0 = 2` (`T2 < 22272`)
        change T2 < 22272 at hTj0
        right; right; right; right; right
        have hmodD : 239872 ≤ (ry + rD.val) % 262144 := by dsimp only [T2] at hTj0; omega
        refine ⟨hmodD, ?_⟩
        by_cases hD0 : rD.val = 0
        · conv_rhs => simp only [show (rHalf (v.get R z d i)).val = rD.val from rfl, hD0, ↓reduceIte]
          have hry2 : 239872 ≤ ry := by dsimp only [T2] at hTj0; omega
          have hc1 : (if 262144 ≤ ry + rB.val then (1 : Fin 16384) else 0) + (if T0 ≤ T2 then 1 else 0) = 1 := by
            simp only [T0, T2, hD0]; exact carry_top0 ry rB.val hry hrB hry2
          have hc2 : (if 262144 ≤ ry + rC.val then (1 : Fin 16384) else 0) + (if T1 ≤ T2 then 1 else 0) = 1 := by
            simp only [T1, T2, hD0]; exact carry_top0 ry rC.val hry hrC hry2
          have hc3 : (if 262144 ≤ ry + rD.val then (1 : Fin 16384) else 0) + (if T2 ≤ T2 then 1 else 0) = 1 := by
            simp [hD0, show ¬(262144 ≤ ry) by omega]
          have hc4 : (if 131072 ≤ ry then (1 : Fin 16384) else 0) + (if T3 ≤ T2 then 1 else 0) = 2 := by
            simp only [T2, T3, hD0]; exact carry_top0_loop ry hry hry2
          change (fun p : Fin 7 × Bool =>
            wordTag (uy + qB + (if 262144 ≤ ry + rB.val then 1 else 0) + (if T0 ≤ T2 then 1 else 0)) p.1 p.2 +
            wordTag (uy + qC + (if 262144 ≤ ry + rC.val then 1 else 0) + (if T1 ≤ T2 then 1 else 0)) p.1 p.2 +
            wordTag (uy + qD + (if 262144 ≤ ry + rD.val then 1 else 0) + (if T2 ≤ T2 then 1 else 0)) p.1 p.2 +
            wordTag (2 * uy + (if 131072 ≤ ry then 1 else 0) + (if T3 ≤ T2 then 1 else 0)) p.1 p.2) =
            tagR3LFin qB qC qD (uy + 1) 0
          unfold tagR3LFin; funext p
          simp only [Fin.val_zero, Nat.zero_mod, Nat.zero_div, show (⟨0, by decide⟩ : Fin 16384) = 0 from rfl, add_zero]
          rw [add_assoc (uy + qB), hc1, add_assoc (uy + qC), hc2, add_assoc (uy + qD), hc3, add_assoc (2 * uy), hc4]
          exact hcongr4 p _ _ _ _ _ _ _ _ (by ring) (by ring) (by ring) (by ring)
        · conv_rhs => simp only [show (rHalf (v.get R z d i)).val = rD.val from rfl, hD0, ↓reduceIte]
          set sft : Fin 16384 := if ry + rD.val < 262144 then 0 else 1
          have hc1 : (if 262144 ≤ ry + rB.val then (1 : Fin 16384) else 0) + (if T0 ≤ T2 then 1 else 0) =
              sft + (if rD.val ≤ rB.val then 1 else 0) := carry_ev_other ry rD.val rB.val hry hrD hrB hTj0 hD0
          have hc2 : (if 262144 ≤ ry + rC.val then (1 : Fin 16384) else 0) + (if T1 ≤ T2 then 1 else 0) =
              sft + (if rD.val ≤ rC.val then 1 else 0) := carry_ev_other ry rD.val rC.val hry hrD hrC hTj0 hD0
          have hc3 : (if 262144 ≤ ry + rD.val then (1 : Fin 16384) else 0) + (if T2 ≤ T2 then 1 else 0) = sft + 1 :=
            carry_ev_self ry rD.val hry hrD
          have hc4 : (if 131072 ≤ ry then (1 : Fin 16384) else 0) + (if T3 ≤ T2 then 1 else 0) =
              2 * sft + (if rD.val ≤ 131072 then 1 else 0) := carry_ev_loop_r3 ry rD.val hry hrD hTj0 hD0
          change (fun p : Fin 7 × Bool =>
            wordTag (uy + qB + (if 262144 ≤ ry + rB.val then 1 else 0) + (if T0 ≤ T2 then 1 else 0)) p.1 p.2 +
            wordTag (uy + qC + (if 262144 ≤ ry + rC.val then 1 else 0) + (if T1 ≤ T2 then 1 else 0)) p.1 p.2 +
            wordTag (uy + qD + (if 262144 ≤ ry + rD.val then 1 else 0) + (if T2 ≤ T2 then 1 else 0)) p.1 p.2 +
            wordTag (2 * uy + (if 131072 ≤ ry then 1 else 0) + (if T3 ≤ T2 then 1 else 0)) p.1 p.2) =
            tagR3LFin qB qC qD (uy + sft) ⟨(if rD.val ≤ rB.val then 1 else 0) +
              2 * (if rD.val ≤ rC.val then 1 else 0) + 4 + 8 * (if rD.val ≤ 131072 then 1 else 0), _⟩
          unfold tagR3LFin; funext p
          obtain ⟨hb0, hb1, hb2, hb3⟩ := hbits4 (if rD.val ≤ rB.val then 1 else 0)
            (if rD.val ≤ rC.val then 1 else 0) 1 (if rD.val ≤ 131072 then 1 else 0)
            (by split_ifs <;> decide) (by split_ifs <;> decide) (by decide) (by split_ifs <;> decide)
          simp only [mul_one] at hb0 hb1 hb2 hb3
          have hf0 : (⟨if rD.val ≤ rB.val then 1 else 0, by split_ifs <;> decide⟩ : Fin 16384) =
              if rD.val ≤ rB.val then 1 else 0 := by split_ifs <;> rfl
          have hf1 : (⟨if rD.val ≤ rC.val then 1 else 0, by split_ifs <;> decide⟩ : Fin 16384) =
              if rD.val ≤ rC.val then 1 else 0 := by split_ifs <;> rfl
          have hf3 : (⟨if rD.val ≤ 131072 then 1 else 0, by split_ifs <;> decide⟩ : Fin 16384) =
              if rD.val ≤ 131072 then 1 else 0 := by split_ifs <;> rfl
          rw [add_assoc (uy + qB), hc1, add_assoc (uy + qC), hc2, add_assoc (uy + qD), hc3, add_assoc (2 * uy), hc4]
          simp only [hb0, hb1, hb2, hb3, hf0, hf1, hf3, show (⟨1, by decide⟩ : Fin 16384) = 1 from rfl]
          exact hcongr4 p _ _ _ _ _ _ _ _ (by ring) (by ring) (by ring) (by ring)
      · -- `j0 = 3` (`T3 < 22272`)
        change T3 < 22272 at hTj0
        by_cases hhi : 131072 ≤ ry
        · right; left
          have hry2 : 239872 ≤ ry := by dsimp only [T3] at hTj0; omega
          refine ⟨hry2, ?_⟩
          have hc1 : (if 262144 ≤ ry + rB.val then (1 : Fin 16384) else 0) + (if T0 ≤ T3 then 1 else 0) = 1 :=
            carry_top ry rB.val hry hrB hry2
          have hc2 : (if 262144 ≤ ry + rC.val then (1 : Fin 16384) else 0) + (if T1 ≤ T3 then 1 else 0) = 1 :=
            carry_top ry rC.val hry hrC hry2
          have hc3 : (if 262144 ≤ ry + rD.val then (1 : Fin 16384) else 0) + (if T2 ≤ T3 then 1 else 0) = 1 :=
            carry_top ry rD.val hry hrD hry2
          have hc4 : (if 131072 ≤ ry then (1 : Fin 16384) else 0) + (if T3 ≤ T3 then 1 else 0) = 2 := by
            simp only [hhi, le_rfl, ↓reduceIte]; rfl
          change (fun p : Fin 7 × Bool =>
            wordTag (uy + qB + (if 262144 ≤ ry + rB.val then 1 else 0) + (if T0 ≤ T3 then 1 else 0)) p.1 p.2 +
            wordTag (uy + qC + (if 262144 ≤ ry + rC.val then 1 else 0) + (if T1 ≤ T3 then 1 else 0)) p.1 p.2 +
            wordTag (uy + qD + (if 262144 ≤ ry + rD.val then 1 else 0) + (if T2 ≤ T3 then 1 else 0)) p.1 p.2 +
            wordTag (2 * uy + (if 131072 ≤ ry then 1 else 0) + (if T3 ≤ T3 then 1 else 0)) p.1 p.2) =
            tagR3LFin qB qC qD (uy + 1) 0
          unfold tagR3LFin; funext p
          simp only [Fin.val_zero, Nat.zero_mod, Nat.zero_div, show (⟨0, by decide⟩ : Fin 16384) = 0 from rfl, add_zero]
          rw [add_assoc (uy + qB), hc1, add_assoc (uy + qC), hc2, add_assoc (uy + qD), hc3, add_assoc (2 * uy), hc4]
          exact hcongr4 p _ _ _ _ _ _ _ _ (by ring) (by ring) (by ring) (by ring)
        · right; right; left
          have hry1 : 108800 ≤ ry ∧ ry < 131072 := by dsimp only [T3] at hTj0; omega
          refine ⟨hry1.1, hry1.2, ?_⟩
          have hc1 : (if 262144 ≤ ry + rB.val then (1 : Fin 16384) else 0) + (if T0 ≤ T3 then 1 else 0) =
              if 131072 ≤ rB.val then 1 else 0 := carry_mid ry rB.val hry1.2 hrB hry1.1
          have hc2 : (if 262144 ≤ ry + rC.val then (1 : Fin 16384) else 0) + (if T1 ≤ T3 then 1 else 0) =
              if 131072 ≤ rC.val then 1 else 0 := carry_mid ry rC.val hry1.2 hrC hry1.1
          have hc3 : (if 262144 ≤ ry + rD.val then (1 : Fin 16384) else 0) + (if T2 ≤ T3 then 1 else 0) =
              if 131072 ≤ rD.val then 1 else 0 := carry_mid ry rD.val hry1.2 hrD hry1.1
          have hc4 : (if 131072 ≤ ry then (1 : Fin 16384) else 0) + (if T3 ≤ T3 then 1 else 0) = 1 := by
            simp only [hhi, le_rfl, ↓reduceIte, zero_add]
          change (fun p : Fin 7 × Bool =>
            wordTag (uy + qB + (if 262144 ≤ ry + rB.val then 1 else 0) + (if T0 ≤ T3 then 1 else 0)) p.1 p.2 +
            wordTag (uy + qC + (if 262144 ≤ ry + rC.val then 1 else 0) + (if T1 ≤ T3 then 1 else 0)) p.1 p.2 +
            wordTag (uy + qD + (if 262144 ≤ ry + rD.val then 1 else 0) + (if T2 ≤ T3 then 1 else 0)) p.1 p.2 +
            wordTag (2 * uy + (if 131072 ≤ ry then 1 else 0) + (if T3 ≤ T3 then 1 else 0)) p.1 p.2) =
            tagR3LFin qB qC qD uy ⟨(if 131072 ≤ rB.val then 1 else 0) + 2 * (if 131072 ≤ rC.val then 1 else 0) +
              4 * (if 131072 ≤ rD.val then 1 else 0) + 8, _⟩
          unfold tagR3LFin; funext p
          obtain ⟨hb0, hb1, hb2, hb3⟩ := hbits4 (if 131072 ≤ rB.val then 1 else 0)
            (if 131072 ≤ rC.val then 1 else 0) (if 131072 ≤ rD.val then 1 else 0) 1
            (by split_ifs <;> decide) (by split_ifs <;> decide) (by split_ifs <;> decide) (by decide)
          simp only [mul_one] at hb0 hb1 hb2 hb3
          have hf0 : (⟨if 131072 ≤ rB.val then 1 else 0, by split_ifs <;> decide⟩ : Fin 16384) =
              if 131072 ≤ rB.val then 1 else 0 := by split_ifs <;> rfl
          have hf1 : (⟨if 131072 ≤ rC.val then 1 else 0, by split_ifs <;> decide⟩ : Fin 16384) =
              if 131072 ≤ rC.val then 1 else 0 := by split_ifs <;> rfl
          have hf2 : (⟨if 131072 ≤ rD.val then 1 else 0, by split_ifs <;> decide⟩ : Fin 16384) =
              if 131072 ≤ rD.val then 1 else 0 := by split_ifs <;> rfl
          rw [add_assoc (uy + qB), hc1, add_assoc (uy + qC), hc2, add_assoc (uy + qD), hc3, add_assoc (2 * uy), hc4]
          simp only [hb0, hb1, hb2, hb3, hf0, hf1, hf2, show (⟨1, by decide⟩ : Fin 16384) = 1 from rfl]
  · -- `hΨwid`: `Ψ R z xb ≤ Ψwid R z (xb + widen off)`
    intro R z xb off
    refine Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) fun i _ => Real.sqrt_le_sqrt ?_
    set yb := (xb + widen off) i
    set xc := v.get R z c i; set xd := v.get R z d i
    have hδ : (off i).val < 22272 := (off i).isLt
    have hw_eq : yb = xb i + ⟨(off i).val, by omega⟩ := by simp only [yb, widen, Pi.add_apply]
    obtain ⟨hqx, hrx⟩ := half_widen (xb i) (δ := (off i).val) (by omega)
    rw [← hw_eq] at hqx hrx
    have hbox_le : ∀ {a0 : ℕ}, a0 ≤ (rHalf (xb i)).val → (rHalf (xb i)).val < a0 + 22272 →
        Zword (xb i) xc xd ≤ Zbox (qHalf (xb i)) (qHalf xc) (qHalf xd) a0 (rHalf xc) (rHalf xd) := fun hlo hhi =>
      Finset.sum_le_sum fun sa _ => Finset.sum_le_sum fun sb _ =>
        mul_le_mul_of_nonneg_right (mul_le_mul
          (wR3LExact_le_box (rHalf (xb i)) (rHalf xc) (rHalf xd) hlo hhi sa)
          (wR3LExact_le_box (rHalf (xb i)) (rHalf xc) (rHalf xd) hlo hhi sb)
          (wR3LExact_nonneg _ _ _ _) (wR3LBox_nonneg _ _ _ _)) (CR3LFixed_nonneg _ _ _ _ _)
    change Zword (xb i) xc xd ≤
      if (rHalf yb).val < 239872 then Zbox (qHalf yb) (qHalf xc) (qHalf xd) (rHalf yb).val (rHalf xc) (rHalf xd)
      else Zbox (qHalf yb) (qHalf xc) (qHalf xd) 239872 (rHalf xc) (rHalf xd) +
           Zbox (qHalf yb + 1) (qHalf xc) (qHalf xd) 0 (rHalf xc) (rHalf xd)
    by_cases hlt : (rHalf yb).val < 239872
    · simp only [hlt, ↓reduceIte]
      have hnw : ¬(262144 ≤ (rHalf yb).val + (off i).val) := by omega
      simp only [hnw, ↓reduceIte, add_zero] at hqx
      rw [← hqx]
      exact hbox_le (by omega) (by omega)
    · simp only [hlt, ↓reduceIte]
      by_cases hwrap : 262144 ≤ (rHalf yb).val + (off i).val
      · simp only [hwrap, ↓reduceIte] at hqx
        rw [← hqx]
        exact le_add_of_nonneg_of_le (hZbox_nn _ _ _ _ _ _) (hbox_le (by omega) (by omega))
      · simp only [hwrap, ↓reduceIte, add_zero] at hqx
        rw [← hqx]
        exact le_add_of_le_of_nonneg (hbox_le (by omega) (by omega)) (hZbox_nn _ _ _ _ _ _)
  · -- `hQ`: `𝔼 ya, flag (Q R z ya) ≤ (√(1/2))^(5516 - w.card) * Ψ R z (v.get R z b)`
    intro R z
    let cnt (i : Suffix) (ya : Word) (z0 : Fin 7 × Bool → ZMod 2) : ℝ :=
      let uy := qHalf ya; let ry := (rHalf ya).val
      let qB := qHalf (v.get R z b i); let rB := rHalf (v.get R z b i)
      let qC := qHalf (v.get R z c i); let rC := rHalf (v.get R z c i)
      let qD := qHalf (v.get R z d i); let rD := rHalf (v.get R z d i)
      let s0 : Fin 16 := ⟨(if 262144 ≤ ry + rB.val then 1 else 0) +
        2 * (if 262144 ≤ ry + rC.val then 1 else 0) +
        4 * (if 262144 ≤ ry + rD.val then 1 else 0) +
        8 * (if 131072 ≤ ry then 1 else 0), by split_ifs <;> omega⟩
      let s3 : Fin 16 := ⟨(if 131072 ≤ rB.val then 1 else 0) +
        2 * (if 131072 ≤ rC.val then 1 else 0) +
        4 * (if 131072 ≤ rD.val then 1 else 0) + 8, by split_ifs <;> omega⟩
      let sftB : Fin 16384 := if ry + rB.val < 262144 then 0 else 1
      let sB : Fin 16 := if rB.val = 0 then 0 else sEv1 rC rD rB.val
      let sftC : Fin 16384 := if ry + rC.val < 262144 then 0 else 1
      let sC : Fin 16 := if rC.val = 0 then 0 else
        ⟨(if rC.val ≤ rB.val then 1 else 0) + 2 + 4 * (if rC.val ≤ rD.val then 1 else 0) +
         8 * (if rC.val ≤ 131072 then 1 else 0), by split_ifs <;> omega⟩
      let sftD : Fin 16384 := if ry + rD.val < 262144 then 0 else 1
      let sD : Fin 16 := if rD.val = 0 then 0 else
        ⟨(if rD.val ≤ rB.val then 1 else 0) + 2 * (if rD.val ≤ rC.val then 1 else 0) + 4 +
         8 * (if rD.val ≤ 131072 then 1 else 0), by split_ifs <;> omega⟩
      flag (z0 = tagR3LFin qB qC qD uy s0) +
      flag (239872 ≤ ry ∧ z0 = tagR3LFin qB qC qD (uy + 1) 0) +
      flag (108800 ≤ ry ∧ ry < 131072 ∧ z0 = tagR3LFin qB qC qD uy s3) +
      flag (239872 ≤ (ry + rB.val) % 262144 ∧ z0 = tagR3LFin qB qC qD (uy + (if rB.val = 0 then 1 else sftB)) sB) +
      flag (239872 ≤ (ry + rC.val) % 262144 ∧ z0 = tagR3LFin qB qC qD (uy + (if rC.val = 0 then 1 else sftC)) sC) +
      flag (239872 ≤ (ry + rD.val) % 262144 ∧ z0 = tagR3LFin qB qC qD (uy + (if rD.val = 0 then 1 else sftD)) sD)
    have hcov_le : ∀ i ya z0, flag (cov (v.get R z b) (v.get R z c) (v.get R z d) i ya z0) ≤ cnt i ya z0 :=
      fun i ya z0 => by
        dsimp only [cov, cnt]
        have h6 : ∀ a1 a2 a3 a4 a5 a6 : ℝ, a1 + a2 + a3 + a4 + a5 + a6 = a1 + (a2 + (a3 + (a4 + (a5 + a6)))) :=
          fun _ _ _ _ _ _ => by ring
        rw [h6]
        refine (flag_union id).trans (add_le_add le_rfl ?_)
        refine (flag_union id).trans (add_le_add le_rfl ?_)
        refine (flag_union id).trans (add_le_add le_rfl ?_)
        refine (flag_union id).trans (add_le_add le_rfl (flag_union id))
    have hsc := space_cover_le_targets w (v.get R z) (cov (v.get R z b) (v.get R z c) (v.get R z d)) cnt
      (fun _ _ _ => add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (flag_nonneg _) (flag_nonneg _))
        (flag_nonneg _)) (flag_nonneg _)) (flag_nonneg _)) (flag_nonneg _)) hcov_le
    refine hsc.trans ?_
    let μ : Suffix → (Fin 7 × Bool → ZMod 2) → ℝ := fun i z0 => 𝔼 ya : Word, cnt i ya z0
    have htl := targets_lf_bound w (v.get R z) μ
      (fun i z0 => Finset.expect_nonneg fun _ _ => add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (flag_nonneg _) (flag_nonneg _)) (flag_nonneg _)) (flag_nonneg _)) (flag_nonneg _)) (flag_nonneg _))
      (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)) (by rw [Real.sqrt_le_one]; norm_num)
    refine htl.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Real.sqrt_nonneg _) _))
    refine Finset.prod_le_prod₀ (fun i _ => lfFactor_nonneg (Real.sqrt_pos.mpr (by norm_num)) _ (fun _ => abs_nonneg _)) fun i _ => ?_
    refine (lfFactor_le_l2 _ (fun _ => abs_nonneg _)).trans (Real.sqrt_le_sqrt ?_)
    set qB := qHalf (v.get R z b i); set rB := rHalf (v.get R z b i)
    set qC := qHalf (v.get R z c i); set rC := rHalf (v.get R z c i)
    set qD := qHalf (v.get R z d i); set rD := rHalf (v.get R z d i)
    have hwalsh : ∀ ξ : Fin 7 × Bool → ZMod 2,
        (∑ z0 : Fin 7 × Bool → ZMod 2, μ i z0 * chi ξ z0) =
          ∑ s : Fin 16, wR3LExact rB rC rD s * (𝔼 u : Fin 16384, chi ξ (tagR3LFin qB qC qD u s)) := by
      intro ξ
      have hsw : (∑ z0 : Fin 7 × Bool → ZMod 2, μ i z0 * chi ξ z0) =
          𝔼 ya : Word, ∑ z0 : Fin 7 × Bool → ZMod 2, cnt i ya z0 * chi ξ z0 := by
        simp only [μ, Finset.expect_mul]; rw [← Finset.expect_sum_comm]
      rw [hsw]
      have h1 : ∀ (P : Prop) (z1 : Fin 7 × Bool → ZMod 2),
          (∑ z0 : Fin 7 × Bool → ZMod 2, flag (P ∧ z0 = z1) * chi ξ z0) = flag P * chi ξ z1 := fun P z1 => by
        rw [Finset.sum_eq_single z1]
        · by_cases hP : P <;> simp [flag, hP]
        · intro z0 _ hz0; rw [flag_false (fun h => hz0 h.2), zero_mul]
        · intro h; exact absurd (Finset.mem_univ z1) h
      have h1' : ∀ z1 : Fin 7 × Bool → ZMod 2,
          (∑ z0 : Fin 7 × Bool → ZMod 2, flag (z0 = z1) * chi ξ z0) = chi ξ z1 := fun z1 => by
        rw [Finset.sum_eq_single z1]
        · rw [flag_true rfl, one_mul]
        · intro z0 _ hz0; rw [flag_false hz0, zero_mul]
        · intro h; exact absurd (Finset.mem_univ z1) h
      let s3 : Fin 16 := ⟨(if 131072 ≤ rB.val then 1 else 0) + 2 * (if 131072 ≤ rC.val then 1 else 0) +
        4 * (if 131072 ≤ rD.val then 1 else 0) + 8, by split_ifs <;> omega⟩
      let sB : Fin 16 := if rB.val = 0 then 0 else sEv1 rC rD rB.val
      let sC : Fin 16 := if rC.val = 0 then 0 else
        ⟨(if rC.val ≤ rB.val then 1 else 0) + 2 + 4 * (if rC.val ≤ rD.val then 1 else 0) +
         8 * (if rC.val ≤ 131072 then 1 else 0), by split_ifs <;> omega⟩
      let sD : Fin 16 := if rD.val = 0 then 0 else
        ⟨(if rD.val ≤ rB.val then 1 else 0) + 2 * (if rD.val ≤ rC.val then 1 else 0) + 4 +
         8 * (if rD.val ≤ 131072 then 1 else 0), by split_ifs <;> omega⟩
      have hpt : ∀ ya : Word,
          (∑ z0 : Fin 7 × Bool → ZMod 2, cnt i ya z0 * chi ξ z0) =
          let uy := qHalf ya; let ry := (rHalf ya).val
          let s0 : Fin 16 := ⟨(if 262144 ≤ ry + rB.val then 1 else 0) +
            2 * (if 262144 ≤ ry + rC.val then 1 else 0) +
            4 * (if 262144 ≤ ry + rD.val then 1 else 0) +
            8 * (if 131072 ≤ ry then 1 else 0), by split_ifs <;> omega⟩
          let sftB : Fin 16384 := if ry + rB.val < 262144 then 0 else 1
          let sftC : Fin 16384 := if ry + rC.val < 262144 then 0 else 1
          let sftD : Fin 16384 := if ry + rD.val < 262144 then 0 else 1
          chi ξ (tagR3LFin qB qC qD uy s0) +
          flag (239872 ≤ ry) * chi ξ (tagR3LFin qB qC qD (uy + 1) 0) +
          flag (108800 ≤ ry ∧ ry < 131072) * chi ξ (tagR3LFin qB qC qD uy s3) +
          flag (239872 ≤ (ry + rB.val) % 262144) * chi ξ (tagR3LFin qB qC qD (uy + (if rB.val = 0 then 1 else sftB)) sB) +
          flag (239872 ≤ (ry + rC.val) % 262144) * chi ξ (tagR3LFin qB qC qD (uy + (if rC.val = 0 then 1 else sftC)) sC) +
          flag (239872 ≤ (ry + rD.val) % 262144) * chi ξ (tagR3LFin qB qC qD (uy + (if rD.val = 0 then 1 else sftD)) sD) := by
        intro ya
        simp only [cnt, add_mul, Finset.sum_add_distrib, h1', ← and_assoc, h1]; rfl
      simp_rw [hpt]
      let g (p : Fin 16384 × Fin 262144) : ℝ :=
        let s0 : Fin 16 := ⟨(if 262144 ≤ p.2.val + rB.val then 1 else 0) +
          2 * (if 262144 ≤ p.2.val + rC.val then 1 else 0) +
          4 * (if 262144 ≤ p.2.val + rD.val then 1 else 0) +
          8 * (if 131072 ≤ p.2.val then 1 else 0), by split_ifs <;> omega⟩
        let sftB : Fin 16384 := if p.2.val + rB.val < 262144 then 0 else 1
        let sftC : Fin 16384 := if p.2.val + rC.val < 262144 then 0 else 1
        let sftD : Fin 16384 := if p.2.val + rD.val < 262144 then 0 else 1
        chi ξ (tagR3LFin qB qC qD p.1 s0) +
        flag (239872 ≤ p.2.val) * chi ξ (tagR3LFin qB qC qD (p.1 + 1) 0) +
        flag (108800 ≤ p.2.val ∧ p.2.val < 131072) * chi ξ (tagR3LFin qB qC qD p.1 s3) +
        flag (239872 ≤ (p.2.val + rB.val) % 262144) * chi ξ (tagR3LFin qB qC qD (p.1 + (if rB.val = 0 then 1 else sftB)) sB) +
        flag (239872 ≤ (p.2.val + rC.val) % 262144) * chi ξ (tagR3LFin qB qC qD (p.1 + (if rC.val = 0 then 1 else sftC)) sC) +
        flag (239872 ≤ (p.2.val + rD.val) % 262144) * chi ξ (tagR3LFin qB qC qD (p.1 + (if rD.val = 0 then 1 else sftD)) sD)
      rw [Fintype.expect_equiv qrHalfEquiv (fun ya => g (qHalf ya, rHalf ya)) g (fun _ => rfl),
        ← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
      dsimp only [g]
      have hsh : ∀ (sft : Fin 16384) (s : Fin 16),
          (𝔼 u : Fin 16384, chi ξ (tagR3LFin qB qC qD (u + sft) s)) =
            𝔼 u : Fin 16384, chi ξ (tagR3LFin qB qC qD u s) := fun sft s =>
        Fintype.expect_equiv (Equiv.addRight sft) _ _ fun _ => rfl
      have hcnt239 : (𝔼 ry : Fin 262144, flag (239872 ≤ ry.val)) = (87 / 1024 : ℝ) := by
        rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
        have hcard : (∑ ry : Fin 262144, flag (239872 ≤ ry.val)) = 22272 := by
          have h1a : (∑ ry : Fin 262144, flag (239872 ≤ ry.val)) =
              ((Finset.univ.filter (fun ry : Fin 262144 => 239872 ≤ ry.val)).card : ℝ) := by
            rw [Finset.card_filter, Nat.cast_sum]
            exact Finset.sum_congr rfl fun r _ => by unfold flag; split <;> simp
          rw [h1a]
          have h2a : (Finset.univ.filter (fun ry : Fin 262144 => 239872 ≤ ry.val)).card = 22272 := by
            have hbij : (Finset.univ.filter (fun ry : Fin 262144 => 239872 ≤ ry.val)) =
                (Finset.univ : Finset (Fin 22272)).image (fun k => ⟨239872 + k.val, by have := k.isLt; omega⟩) := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              exact ⟨fun hr => ⟨⟨r.val - 239872, by have := r.isLt; omega⟩, Fin.ext (by dsimp only; omega)⟩,
                fun ⟨k, hk⟩ => by have := congrArg Fin.val hk; dsimp only at this; omega⟩
            rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
              have := congrArg Fin.val h; dsimp only at this; omega)), Finset.card_univ, Fintype.card_fin]
          exact_mod_cast h2a
        rw [hcard]; norm_num
      have hcnt108 : (𝔼 ry : Fin 262144, flag (108800 ≤ ry.val ∧ ry.val < 131072)) = (87 / 1024 : ℝ) := by
        rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
        have hcard : (∑ ry : Fin 262144, flag (108800 ≤ ry.val ∧ ry.val < 131072)) = 22272 := by
          have h1a : (∑ ry : Fin 262144, flag (108800 ≤ ry.val ∧ ry.val < 131072)) =
              ((Finset.univ.filter (fun ry : Fin 262144 => 108800 ≤ ry.val ∧ ry.val < 131072)).card : ℝ) := by
            rw [Finset.card_filter, Nat.cast_sum]
            exact Finset.sum_congr rfl fun r _ => by unfold flag; split <;> simp
          rw [h1a]
          have h2a : (Finset.univ.filter (fun ry : Fin 262144 => 108800 ≤ ry.val ∧ ry.val < 131072)).card = 22272 := by
            have hbij : (Finset.univ.filter (fun ry : Fin 262144 => 108800 ≤ ry.val ∧ ry.val < 131072)) =
                (Finset.univ : Finset (Fin 22272)).image (fun k => ⟨108800 + k.val, by have := k.isLt; omega⟩) := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              exact ⟨fun hr => ⟨⟨r.val - 108800, by omega⟩, Fin.ext (by dsimp only; omega)⟩,
                fun ⟨k, hk⟩ => by have := congrArg Fin.val hk; dsimp only at this; have := k.isLt; omega⟩
            rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
              have := congrArg Fin.val h; dsimp only at this; omega)), Finset.card_univ, Fintype.card_fin]
          exact_mod_cast h2a
        rw [hcard]; norm_num
      have hcnt_sh : ∀ r0 : Fin 262144, (𝔼 ry : Fin 262144, flag (239872 ≤ (ry.val + r0.val) % 262144)) = (87 / 1024 : ℝ) :=
        fun r0 => by
          rw [Fintype.expect_equiv (Equiv.addRight r0) _ (fun ry : Fin 262144 => flag (239872 ≤ ry.val))
            (fun ry => by simp only [Equiv.coe_addRight, Fin.val_add])]
          exact hcnt239
      let E (s : Fin 16) : ℝ := 𝔼 u : Fin 16384, chi ξ (tagR3LFin qB qC qD u s)
      have hinner : ∀ ry : Fin 262144,
          (𝔼 u : Fin 16384,
            let s0 : Fin 16 := ⟨(if 262144 ≤ ry.val + rB.val then 1 else 0) +
              2 * (if 262144 ≤ ry.val + rC.val then 1 else 0) +
              4 * (if 262144 ≤ ry.val + rD.val then 1 else 0) +
              8 * (if 131072 ≤ ry.val then 1 else 0), by split_ifs <;> omega⟩
            let sftB : Fin 16384 := if ry.val + rB.val < 262144 then 0 else 1
            let sftC : Fin 16384 := if ry.val + rC.val < 262144 then 0 else 1
            let sftD : Fin 16384 := if ry.val + rD.val < 262144 then 0 else 1
            chi ξ (tagR3LFin qB qC qD u s0) +
            flag (239872 ≤ ry.val) * chi ξ (tagR3LFin qB qC qD (u + 1) 0) +
            flag (108800 ≤ ry.val ∧ ry.val < 131072) * chi ξ (tagR3LFin qB qC qD u s3) +
            flag (239872 ≤ (ry.val + rB.val) % 262144) * chi ξ (tagR3LFin qB qC qD (u + (if rB.val = 0 then 1 else sftB)) sB) +
            flag (239872 ≤ (ry.val + rC.val) % 262144) * chi ξ (tagR3LFin qB qC qD (u + (if rC.val = 0 then 1 else sftC)) sC) +
            flag (239872 ≤ (ry.val + rD.val) % 262144) * chi ξ (tagR3LFin qB qC qD (u + (if rD.val = 0 then 1 else sftD)) sD)) =
          (∑ s : Fin 16, flag ((if 262144 ≤ ry.val + rB.val then 1 else 0) = s.val % 2 ∧
              (if 262144 ≤ ry.val + rC.val then 1 else 0) = (s.val / 2) % 2 ∧
              (if 262144 ≤ ry.val + rD.val then 1 else 0) = (s.val / 4) % 2 ∧
              (if 131072 ≤ ry.val then 1 else 0) = (s.val / 8) % 2) * E s) +
          flag (239872 ≤ ry.val) * E 0 +
          flag (108800 ≤ ry.val ∧ ry.val < 131072) * E s3 +
          flag (239872 ≤ (ry.val + rB.val) % 262144) * E sB +
          flag (239872 ≤ (ry.val + rC.val) % 262144) * E sC +
          flag (239872 ≤ (ry.val + rD.val) % 262144) * E sD := by
        intro ry
        have hE : ∀ s : Fin 16, (𝔼 u : Fin 16384, chi ξ (tagR3LFin qB qC qD u s)) = E s := fun _ => rfl
        simp only [Finset.expect_add_distrib, ← Finset.mul_expect, hsh, hE]
        let s0 : Fin 16 := ⟨(if 262144 ≤ ry.val + rB.val then 1 else 0) +
          2 * (if 262144 ≤ ry.val + rC.val then 1 else 0) +
          4 * (if 262144 ≤ ry.val + rD.val then 1 else 0) +
          8 * (if 131072 ≤ ry.val then 1 else 0), by split_ifs <;> omega⟩
        have hhead : E s0 = ∑ s : Fin 16, flag ((if 262144 ≤ ry.val + rB.val then 1 else 0) = s.val % 2 ∧
            (if 262144 ≤ ry.val + rC.val then 1 else 0) = (s.val / 2) % 2 ∧
            (if 262144 ≤ ry.val + rD.val then 1 else 0) = (s.val / 4) % 2 ∧
            (if 131072 ≤ ry.val then 1 else 0) = (s.val / 8) % 2) * E s := by
          rw [Finset.sum_eq_single s0]
          · have hbits4' : ∀ b0 b1 b2 b3 : ℕ, b0 < 2 → b1 < 2 → b2 < 2 → b3 < 2 →
                b0 = (b0 + 2 * b1 + 4 * b2 + 8 * b3) % 2 ∧
                b1 = ((b0 + 2 * b1 + 4 * b2 + 8 * b3) / 2) % 2 ∧
                b2 = ((b0 + 2 * b1 + 4 * b2 + 8 * b3) / 4) % 2 ∧
                b3 = ((b0 + 2 * b1 + 4 * b2 + 8 * b3) / 8) % 2 := fun _ _ _ _ _ _ _ _ => by omega
            have hp : (if 262144 ≤ ry.val + rB.val then 1 else 0) = s0.val % 2 ∧
                (if 262144 ≤ ry.val + rC.val then 1 else 0) = (s0.val / 2) % 2 ∧
                (if 262144 ≤ ry.val + rD.val then 1 else 0) = (s0.val / 4) % 2 ∧
                (if 131072 ≤ ry.val then 1 else 0) = (s0.val / 8) % 2 :=
              hbits4' _ _ _ _ (by split_ifs <;> decide) (by split_ifs <;> decide)
                (by split_ifs <;> decide) (by split_ifs <;> decide)
            rw [flag_true hp, one_mul]
          · intro s _ hs
            have hne : ¬((if 262144 ≤ ry.val + rB.val then 1 else 0) = s.val % 2 ∧
                (if 262144 ≤ ry.val + rC.val then 1 else 0) = (s.val / 2) % 2 ∧
                (if 262144 ≤ ry.val + rD.val then 1 else 0) = (s.val / 4) % 2 ∧
                (if 131072 ≤ ry.val then 1 else 0) = (s.val / 8) % 2) := by
              intro hc; apply hs; apply Fin.ext; dsimp only [s0]; have := s.isLt; omega
            rw [flag_false hne, zero_mul]
          · intro h; exact absurd (Finset.mem_univ s0) h
        exact congrArg (fun t => t + flag (239872 ≤ ry.val) * E 0 +
          flag (108800 ≤ ry.val ∧ ry.val < 131072) * E s3 +
          flag (239872 ≤ (ry.val + rB.val) % 262144) * E sB +
          flag (239872 ≤ (ry.val + rC.val) % 262144) * E sC +
          flag (239872 ≤ (ry.val + rD.val) % 262144) * E sD) hhead
      simp_rw [hinner, Finset.expect_add_distrib, ← Finset.expect_mul, Finset.expect_sum_comm, ← Finset.expect_mul]
      rw [hcnt239, hcnt108, hcnt_sh rB, hcnt_sh rC, hcnt_sh rD]
      have hsingle : ∀ (s0 : Fin 16) (P : Fin 16 → Prop), (∀ s : Fin 16, P s ↔ s = s0) →
          (87 / 1024 : ℝ) * E s0 = ∑ s : Fin 16, flag (P s) * (87 / 1024 : ℝ) * E s := fun s0 P hP => by
        rw [Finset.sum_eq_single s0]
        · rw [flag_true ((hP s0).mpr rfl), one_mul]
        · intro s _ hs; rw [flag_false (mt (hP s).mp hs), zero_mul, zero_mul]
        · intro h; exact absurd (Finset.mem_univ s0) h
      rw [hsingle 0 (fun s => s.val = 0) (fun s => ⟨fun h => Fin.ext h, fun h => by rw [h]; rfl⟩),
          hsingle s3 (fun s => (s.val / 8) % 2 = 1 ∧ (if 131072 ≤ rB.val then 1 else 0) = s.val % 2 ∧
            (if 131072 ≤ rC.val then 1 else 0) = (s.val / 2) % 2 ∧
            (if 131072 ≤ rD.val then 1 else 0) = (s.val / 4) % 2) (fun s => by
            constructor
            · intro h; apply Fin.ext; dsimp only [s3]; have := s.isLt; omega
            · intro h; subst h; dsimp only [s3]; split_ifs <;> omega),
          hsingle sB (fun s => (rB.val = 0 ∧ s = 0) ∨ (rB.val ≠ 0 ∧ s = sEv1 rC rD rB.val)) (fun s => by
            dsimp only [sB]; by_cases hB : rB.val = 0 <;> simp [hB]),
          hsingle sC (fun s => (rC.val = 0 ∧ s = 0) ∨ (rC.val ≠ 0 ∧ (s.val / 2) % 2 = 1 ∧
            (if rC.val ≤ rB.val then 1 else 0) = s.val % 2 ∧
            (if rC.val ≤ rD.val then 1 else 0) = (s.val / 4) % 2 ∧
            (if rC.val ≤ 131072 then 1 else 0) = (s.val / 8) % 2)) (fun s => by
            dsimp only [sC]; by_cases hC : rC.val = 0
            · simp [hC]
            · simp only [hC, false_and, false_or, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
              constructor
              · intro h; apply Fin.ext; dsimp only; have := s.isLt; split_ifs at h ⊢ <;> omega
              · intro h; subst h; dsimp only; split_ifs <;> omega),
          hsingle sD (fun s => (rD.val = 0 ∧ s = 0) ∨ (rD.val ≠ 0 ∧ (s.val / 4) % 2 = 1 ∧
            (if rD.val ≤ rB.val then 1 else 0) = s.val % 2 ∧
            (if rD.val ≤ rC.val then 1 else 0) = (s.val / 2) % 2 ∧
            (if rD.val ≤ 131072 then 1 else 0) = (s.val / 8) % 2)) (fun s => by
            dsimp only [sD]; by_cases hD : rD.val = 0
            · simp [hD]
            · simp only [hD, false_and, false_or, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
              constructor
              · intro h; apply Fin.ext; dsimp only; have := s.isLt; split_ifs at h ⊢ <;> omega
              · intro h; subst h; dsimp only; split_ifs <;> omega)]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => by unfold wR3LExact; ring
    have habs2 : ∀ ξ : Fin 7 × Bool → ZMod 2,
        |∑ z0 : Fin 7 × Bool → ZMod 2, μ i z0 * chi ξ z0| ^ 2 =
        (∑ s : Fin 16, wR3LExact rB rC rD s * (𝔼 u : Fin 16384, chi ξ (tagR3LFin qB qC qD u s))) ^ 2 := fun ξ => by
      rw [hwalsh ξ, sq_abs]
    simp_rw [habs2]
    rw [fourier2_r3l_eq qB qC qD (wR3LExact rB rC rD)]
  · -- `hE`: `𝔼 yb : Space, Ψwid R z yb ≤ (√40)^394`
    intro R z
    rw [expect_prod_pi (fun i (w : Word) => Real.sqrt (Zwid w (v.get R z c i) (v.get R z d i)))]
    have hprod : (Real.sqrt 40) ^ 394 = ∏ _i : Suffix, Real.sqrt 40 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl
    rw [hprod]
    refine Finset.prod_le_prod₀ (fun _ _ => Finset.expect_nonneg fun _ _ => Real.sqrt_nonneg _) fun i _ => ?_
    set xc := v.get R z c i; set xd := v.get R z d i
    set qC := qHalf xc; set rC := rHalf xc
    set qD := qHalf xd; set rD := rHalf xd
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by norm_num)]
    refine (Smooth.square _).trans ?_
    have hsq : (𝔼 yb : Word, (Real.sqrt (Zwid yb xc xd)) ^ 2) = 𝔼 yb : Word, Zwid yb xc xd :=
      Finset.expect_congr rfl fun yb _ => Real.sq_sqrt (by
        dsimp only [Zwid]; split_ifs
        · exact hZbox_nn _ _ _ _ _ _
        · exact add_nonneg (hZbox_nn _ _ _ _ _ _) (hZbox_nn _ _ _ _ _ _))
    rw [hsq]
    rw [Fintype.expect_equiv qrHalfEquiv (fun yb => Zwid yb xc xd)
      (fun p : Fin 16384 × Fin 262144 =>
        if p.2.val < 239872 then Zbox p.1 qC qD p.2.val rC rD
        else Zbox p.1 qC qD 239872 rC rD + Zbox (p.1 + 1) qC qD 0 rC rD) (fun _ => rfl),
      ← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
    have hEbox : ∀ {a0 : ℕ}, a0 + 22272 ≤ 262144 →
        (𝔼 qB' : Fin 16384, Zbox qB' qC qD a0 rC rD) ≤
          (2155 / 1024 : ℝ) ^ 2 * ((2056254720 : ℝ) / (16 : ℝ) ^ 7) := by
      intro a0 ha0
      unfold Zbox
      simp_rw [Finset.expect_sum_comm, ← Finset.mul_expect]
      refine (Finset.sum_le_sum fun sa _ => Finset.sum_le_sum fun sb _ =>
        mul_le_mul_of_nonneg_left (expect_CR3LFixed_le qC qD sa sb)
          (mul_nonneg (wR3LBox_nonneg _ _ _ _) (wR3LBox_nonneg _ _ _ _))).trans ?_
      have hfact : (∑ sa : Fin 16, ∑ sb : Fin 16, wR3LBox a0 rC rD sa * wR3LBox a0 rC rD sb * ((2056254720 : ℝ) / (16 : ℝ) ^ 7)) =
          (∑ s : Fin 16, wR3LBox a0 rC rD s) ^ 2 * ((2056254720 : ℝ) / (16 : ℝ) ^ 7) := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq]
      rw [hfact]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => wR3LBox_nonneg _ _ _ _) (sum_wR3LBox_le ha0 rC rD) 2)
        (by positivity)
    set M : ℝ := (2155 / 1024 : ℝ) ^ 2 * ((2056254720 : ℝ) / (16 : ℝ) ^ 7)
    have hM0 : 0 ≤ M := by positivity
    have hpt_r : ∀ rB' : Fin 262144,
        (𝔼 qB' : Fin 16384,
          if rB'.val < 239872 then Zbox qB' qC qD rB'.val rC rD
          else Zbox qB' qC qD 239872 rC rD + Zbox (qB' + 1) qC qD 0 rC rD) ≤
        (1 + flag (239872 ≤ rB'.val)) * M := by
      intro rB'
      by_cases hlt : rB'.val < 239872
      · simp only [hlt, ↓reduceIte, flag_false (by omega : ¬(239872 ≤ rB'.val)), add_zero, one_mul]
        exact hEbox (by omega)
      · simp only [hlt, ↓reduceIte, flag_true (by omega : 239872 ≤ rB'.val), Finset.expect_add_distrib]
        have hsh1 : (𝔼 qB' : Fin 16384, Zbox (qB' + 1) qC qD 0 rC rD) = 𝔼 qB' : Fin 16384, Zbox qB' qC qD 0 rC rD :=
          Fintype.expect_equiv (Equiv.addRight (1 : Fin 16384)) _ _ fun _ => rfl
        rw [hsh1]
        have h1 := hEbox (a0 := 239872) (by omega)
        have h2 := hEbox (a0 := 0) (by omega)
        linarith
    refine (Finset.expect_le_expect fun rB' _ => hpt_r rB').trans ?_
    rw [← Finset.expect_mul, Finset.expect_add_distrib, Fintype.expect_const]
    have hcnt239 : (𝔼 rB' : Fin 262144, flag (239872 ≤ rB'.val)) = (87 / 1024 : ℝ) := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
      have hcard : (∑ rB' : Fin 262144, flag (239872 ≤ rB'.val)) = 22272 := by
        have h1a : (∑ rB' : Fin 262144, flag (239872 ≤ rB'.val)) =
            ((Finset.univ.filter (fun rB' : Fin 262144 => 239872 ≤ rB'.val)).card : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          exact Finset.sum_congr rfl fun r _ => by unfold flag; split <;> simp
        rw [h1a]
        have h2a : (Finset.univ.filter (fun rB' : Fin 262144 => 239872 ≤ rB'.val)).card = 22272 := by
          have hbij : (Finset.univ.filter (fun rB' : Fin 262144 => 239872 ≤ rB'.val)) =
              (Finset.univ : Finset (Fin 22272)).image (fun k => ⟨239872 + k.val, by have := k.isLt; omega⟩) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨fun hr => ⟨⟨r.val - 239872, by have := r.isLt; omega⟩, Fin.ext (by dsimp only; omega)⟩,
              fun ⟨k, hk⟩ => by have := congrArg Fin.val hk; dsimp only at this; omega⟩
          rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
            have := congrArg Fin.val h; dsimp only at this; omega)), Finset.card_univ, Fintype.card_fin]
        exact_mod_cast h2a
      rw [hcard]; norm_num
    rw [hcnt239]
    have h1111 : (1 + (87 / 1024 : ℝ)) * M = (1111 / 1024 : ℝ) * (2155 / 1024 : ℝ) ^ 2 * ((2056254720 : ℝ) / (16 : ℝ) ^ 7) := by
      dsimp only [M]; ring
    rw [h1111]
    exact cert_r3l_40_real

/-! ## Section 5: Full 7-category Hockey-Stick LF telescoping potential (`≤ 8 * (1 / 2^e)`) -/

private theorem cert_r3l_lf_40_nat :
    4 ^ 4 * (2 ^ 20 * 216) ^ 4 * 40 ^ 394 ≤ 2 ^ 2288 := by
  decide +kernel

private theorem cert_lf_case5_nat :
    2 ^ 160 * 144 ^ 8 * 235 ^ 1576 ≤ 3 ^ 8 * 2 ^ 2148 * 100 ^ 1576 := by
  decide +kernel

private theorem geom_deg1_le' {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (x : ℕ) :
    (∑ n ∈ Finset.range x, r ^ (n + 1)) ≤ r / (1 - r) := by
  have h1 : 0 < 1 - r := sub_pos.mpr hr1
  rw [le_div_iff₀ h1]
  induction x with
  | zero => simp [hr0]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul]
    have hdiff : (∑ k ∈ Finset.range n, r ^ (k + 1)) * (1 - r) = r - r ^ (n + 1) := by
      clear ih; induction n with
      | zero => simp
      | succ m ihm => rw [Finset.sum_range_succ, add_mul, ihm, pow_succ]; ring
    rw [hdiff]; linarith [mul_nonneg (pow_nonneg hr0 (n + 1)) hr0]

private theorem geom_deg2_le' {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (x : ℕ) :
    (∑ n ∈ Finset.range x, (n : ℝ) * r ^ (n + 1)) ≤ (r / (1 - r)) ^ 2 := by
  have h1 : 0 < 1 - r := sub_pos.mpr hr1
  have hdiff : (∑ n ∈ Finset.range x, (n : ℝ) * r ^ (n + 1)) * (1 - r) ≤
      r * (∑ n ∈ Finset.range x, r ^ (n + 1)) := by
    induction x with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, add_mul, mul_add]
      have hid : (∑ n ∈ Finset.range m, (n : ℝ) * r ^ (n + 1)) * (1 - r) =
          r * (∑ n ∈ Finset.range m, r ^ (n + 1)) - (m : ℝ) * r ^ (m + 1) := by
        clear ih; induction m with
        | zero => simp
        | succ k ihk => rw [Finset.sum_range_succ, Finset.sum_range_succ, add_mul, ihk, mul_add]; push_cast; rw [pow_succ]; ring
      rw [hid]; linarith [show (0 : ℝ) ≤ ((m : ℝ) + 1) * (r ^ (m + 1) * r) by positivity]
  calc ∑ n ∈ Finset.range x, (n : ℝ) * r ^ (n + 1)
      ≤ (r * ∑ n ∈ Finset.range x, r ^ (n + 1)) / (1 - r) := (le_div_iff₀ h1).mpr hdiff
    _ ≤ (r * (r / (1 - r))) / (1 - r) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (geom_deg1_le' hr0 hr1 x) hr0) h1.le
    _ = (r / (1 - r)) ^ 2 := by ring

private theorem geom_deg3_le' {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (x : ℕ) :
    (∑ n ∈ Finset.range x, ((Nat.choose n 2 : ℕ) : ℝ) * r ^ (n + 1)) ≤ (r / (1 - r)) ^ 3 := by
  have h1 : 0 < 1 - r := sub_pos.mpr hr1
  have hid : ∀ m : ℕ,
      (∑ n ∈ Finset.range m, ((Nat.choose n 2 : ℕ) : ℝ) * r ^ (n + 1)) * (1 - r) =
      r * (∑ n ∈ Finset.range m, (n : ℝ) * r ^ (n + 1)) -
        ((Nat.choose m 2 : ℕ) : ℝ) * r ^ (m + 1) := by
    intro m; induction m with
    | zero => simp
    | succ k ihk =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, add_mul, ihk, mul_add]
      have hch : (Nat.choose (k + 1) 2 : ℝ) = (Nat.choose k 2 : ℝ) + (k : ℝ) := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; ring
      rw [hch, pow_succ]; ring
  have hdiff : (∑ n ∈ Finset.range x, ((Nat.choose n 2 : ℕ) : ℝ) * r ^ (n + 1)) * (1 - r) ≤
      r * (∑ n ∈ Finset.range x, (n : ℝ) * r ^ (n + 1)) := by
    rw [hid x]; linarith [mul_nonneg (Nat.cast_nonneg (Nat.choose x 2)) (pow_nonneg hr0 (x + 1))]
  calc ∑ n ∈ Finset.range x, ((Nat.choose n 2 : ℕ) : ℝ) * r ^ (n + 1)
      ≤ (r * ∑ n ∈ Finset.range x, (n : ℝ) * r ^ (n + 1)) / (1 - r) := (le_div_iff₀ h1).mpr hdiff
    _ ≤ (r * (r / (1 - r)) ^ 2) / (1 - r) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (geom_deg2_le' hr0 hr1 x) hr0) h1.le
    _ = (r / (1 - r)) ^ 3 := by ring

private theorem hockey_deg2' {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x d : ℕ) :
    ((Nat.choose d 2 : ℕ) : ℝ) * r ^ (x + d) ≤
      ∑ n ∈ Finset.range (x + d), (n : ℝ) * r ^ (n + 1) - ∑ n ∈ Finset.range x, (n : ℝ) * r ^ (n + 1) := by
  rw [Finset.sum_range_add, add_sub_cancel_left]
  have hsum_j : ∑ j ∈ Finset.range d, (j : ℝ) = (Nat.choose d 2 : ℝ) := by
    induction d with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; ring
  calc ((Nat.choose d 2 : ℕ) : ℝ) * r ^ (x + d)
      = ∑ j ∈ Finset.range d, (j : ℝ) * r ^ (x + d) := by rw [← Finset.sum_mul, hsum_j]
    _ ≤ ∑ j ∈ Finset.range d, ((x + j : ℕ) : ℝ) * r ^ (x + j + 1) :=
        Finset.sum_le_sum fun j hj =>
          mul_le_mul (by exact_mod_cast (by omega : j ≤ x + j))
            (pow_le_pow_of_le_one hr0 hr1 (by have := Finset.mem_range.mp hj; omega))
            (pow_nonneg hr0 _) (by positivity)

private theorem hockey_deg3' {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x d : ℕ) :
    ((Nat.choose d 3 : ℕ) : ℝ) * r ^ (x + d) ≤
      ∑ n ∈ Finset.range (x + d), ((Nat.choose n 2 : ℕ) : ℝ) * r ^ (n + 1) -
      ∑ n ∈ Finset.range x, ((Nat.choose n 2 : ℕ) : ℝ) * r ^ (n + 1) := by
  rw [Finset.sum_range_add, add_sub_cancel_left]
  have hsum_j : ∑ j ∈ Finset.range d, ((Nat.choose j 2 : ℕ) : ℝ) = (Nat.choose d 3 : ℝ) := by
    induction d with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]; push_cast; ring
  calc ((Nat.choose d 3 : ℕ) : ℝ) * r ^ (x + d)
      = ∑ j ∈ Finset.range d, ((Nat.choose j 2 : ℕ) : ℝ) * r ^ (x + d) := by rw [← Finset.sum_mul, hsum_j]
    _ ≤ ∑ j ∈ Finset.range d, ((Nat.choose (x + j) 2 : ℕ) : ℝ) * r ^ (x + j + 1) :=
        Finset.sum_le_sum fun j hj =>
          mul_le_mul (by exact_mod_cast Nat.choose_le_choose 2 (by omega : j ≤ x + j))
            (pow_le_pow_of_le_one hr0 hr1 (by have := Finset.mem_range.mp hj; omega))
            (pow_nonneg hr0 _) (by positivity)

/-- Full 7-category per-vertex LF cost (`Cases 1–5`, `r = 3`, `r = 3 + loop`). -/
def lfWideVertexCost (w d : ℕ) : ℝ :=
  lfVertexCost w d +
  ((Nat.choose d 2 : ℕ) : ℝ) * (2 ^ 20 * Real.sqrt ((qrt (1 / 2)) ^ (5516 - w) * (235 / 100 : ℝ) ^ 394)) +
  ((Nat.choose d 3 : ℕ) : ℝ) * (2 ^ 20 * Real.sqrt ((Real.sqrt (1 / 2)) ^ (5516 - w) * (Real.sqrt 40) ^ 394))

/-- Full 7-category telescoping LF potential at remaining slack `x`. -/
def lfWidePotential (b x : ℕ) : ℝ :=
  let r8 := Real.sqrt (qrt (1 / 2))
  let r4 := qrt (1 / 2)
  let cCase5 := 2 ^ 20 * Real.sqrt ((qrt (1 / 2)) ^ (5516 - b) * (235 / 100 : ℝ) ^ 394)
  let cR3L := 2 ^ 20 * Real.sqrt ((Real.sqrt (1 / 2)) ^ (5516 - b) * (Real.sqrt 40) ^ 394)
  lfPotential b x +
  cCase5 * (∑ n ∈ Finset.range x, (n : ℝ) * r8 ^ (n + 1)) +
  cR3L * (∑ n ∈ Finset.range x, ((Nat.choose n 2 : ℕ) : ℝ) * r4 ^ (n + 1))

theorem lfWidePotential_nonneg (b x : ℕ) : 0 ≤ lfWidePotential b x := by
  unfold lfWidePotential
  refine add_nonneg (add_nonneg (lfPotential_nonneg b x) ?_) ?_
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _))
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (qrt_nonneg _) _))

theorem lfWideVertexCost_le_potential_diff {b x d : ℕ} (hd : 1 ≤ d) (hxb : x + d ≤ b) (hb : b ≤ 5516) :
    lfWideVertexCost (b - (x + d)) d ≤ lfWidePotential b (x + d) - lfWidePotential b x := by
  have hsqrt_pow : ∀ (B : ℝ) (n : ℕ), 0 ≤ B → Real.sqrt (B ^ n) = (Real.sqrt B) ^ n := by
    intro B n hB; induction n with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hB _), ih]
  have hsplit_sqrt : ∀ (B M : ℝ), 0 ≤ B → 0 ≤ M →
      Real.sqrt (B ^ (5516 - (b - (x + d))) * M) =
      Real.sqrt (B ^ (5516 - b) * M) * (Real.sqrt B) ^ (x + d) := fun B M hB hM => by
    rw [show 5516 - (b - (x + d)) = (5516 - b) + (x + d) by omega, pow_add, mul_right_comm,
        Real.sqrt_mul (mul_nonneg (pow_nonneg hB _) hM), hsqrt_pow B (x + d) hB]
  have hbase := lfVertexCost_le_potential_diff hd hxb hb
  have h8_0 : (0 : ℝ) ≤ Real.sqrt (qrt (1 / 2)) := Real.sqrt_nonneg _
  have h8_1 : Real.sqrt (qrt (1 / 2)) ≤ 1 := by rw [Real.sqrt_le_one]; exact qrt_half_lt_one
  have h4_0 : (0 : ℝ) ≤ qrt (1 / 2) := qrt_nonneg _
  have h4_1 : qrt (1 / 2) ≤ 1 := qrt_half_lt_one
  unfold lfWideVertexCost lfWidePotential
  rw [hsplit_sqrt (qrt (1 / 2)) ((235 / 100 : ℝ) ^ 394) (qrt_nonneg _) (by positivity),
      hsplit_sqrt (Real.sqrt (1 / 2)) ((Real.sqrt 40) ^ 394) (Real.sqrt_nonneg _) (by positivity)]
  change lfVertexCost (b - (x + d)) d +
      ((Nat.choose d 2 : ℕ) : ℝ) * (2 ^ 20 * (Real.sqrt ((qrt (1 / 2)) ^ (5516 - b) * (235 / 100 : ℝ) ^ 394) *
        Real.sqrt (qrt (1 / 2)) ^ (x + d))) +
      ((Nat.choose d 3 : ℕ) : ℝ) * (2 ^ 20 * (Real.sqrt ((Real.sqrt (1 / 2)) ^ (5516 - b) * (Real.sqrt 40) ^ 394) *
        qrt (1 / 2) ^ (x + d))) ≤ _
  have h5 : ((Nat.choose d 2 : ℕ) : ℝ) * (2 ^ 20 * (Real.sqrt ((qrt (1 / 2)) ^ (5516 - b) * (235 / 100 : ℝ) ^ 394) *
        Real.sqrt (qrt (1 / 2)) ^ (x + d))) ≤
      2 ^ 20 * Real.sqrt ((qrt (1 / 2)) ^ (5516 - b) * (235 / 100 : ℝ) ^ 394) *
        (∑ n ∈ Finset.range (x + d), (n : ℝ) * Real.sqrt (qrt (1 / 2)) ^ (n + 1) -
         ∑ n ∈ Finset.range x, (n : ℝ) * Real.sqrt (qrt (1 / 2)) ^ (n + 1)) := by
    calc _ = 2 ^ 20 * Real.sqrt ((qrt (1 / 2)) ^ (5516 - b) * (235 / 100 : ℝ) ^ 394) *
            (((Nat.choose d 2 : ℕ) : ℝ) * Real.sqrt (qrt (1 / 2)) ^ (x + d)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hockey_deg2' h8_0 h8_1 x d) (by positivity)
  have h6 : ((Nat.choose d 3 : ℕ) : ℝ) * (2 ^ 20 * (Real.sqrt ((Real.sqrt (1 / 2)) ^ (5516 - b) * (Real.sqrt 40) ^ 394) *
        qrt (1 / 2) ^ (x + d))) ≤
      2 ^ 20 * Real.sqrt ((Real.sqrt (1 / 2)) ^ (5516 - b) * (Real.sqrt 40) ^ 394) *
        (∑ n ∈ Finset.range (x + d), ((Nat.choose n 2 : ℕ) : ℝ) * qrt (1 / 2) ^ (n + 1) -
         ∑ n ∈ Finset.range x, ((Nat.choose n 2 : ℕ) : ℝ) * qrt (1 / 2) ^ (n + 1)) := by
    calc _ = 2 ^ 20 * Real.sqrt ((Real.sqrt (1 / 2)) ^ (5516 - b) * (Real.sqrt 40) ^ 394) *
            (((Nat.choose d 3 : ℕ) : ℝ) * qrt (1 / 2) ^ (x + d)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hockey_deg3' h4_0 h4_1 x d) (by positivity)
  linarith

/-- Full 7-category global LF potential ceiling: for ALL `35 ≤ e` and `b + 8 * e ≤ 3368`,
`lfWidePotential b x ≤ 8 * (1 / 2 ^ e)` for every `x : ℕ` (`4 + 3 + 1/4 = 7.25 ≤ 8`)! -/
theorem lfWidePotential_le_eight {b e x : ℕ} (he : 35 ≤ e) (hbe : b + 8 * e ≤ 3368) :
    lfWidePotential b x ≤ 8 * (1 / (2 : ℝ) ^ e) := by
  have hsqrt_lt1 : ∀ {r : ℝ}, 0 ≤ r → r < 1 → Real.sqrt r < 1 := fun hr0 hr1 => by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hr0 hr1
  have hr4_lt : qrt (1 / 2) < 1 := hsqrt_lt1 (Real.sqrt_nonneg _) (hsqrt_lt1 (by norm_num) (by norm_num))
  have hr8_lt : Real.sqrt (qrt (1 / 2)) < 1 := hsqrt_lt1 (qrt_nonneg _) hr4_lt
  have hbase : lfPotential b x ≤ 4 * (1 / (2 : ℝ) ^ e) := lfPotential_le_four he hbe
  -- Case 5 (`r = 2 + loop`): `≤ 3 * (1 / 2^e)`
  have hcase5 : 2 ^ 20 * Real.sqrt ((qrt (1 / 2)) ^ (5516 - b) * (235 / 100 : ℝ) ^ 394) *
      (∑ n ∈ Finset.range x, (n : ℝ) * Real.sqrt (qrt (1 / 2)) ^ (n + 1)) ≤ 3 * (1 / (2 : ℝ) ^ e) := by
    have hhs8 : Real.sqrt (qrt (1 / 2)) / (1 - Real.sqrt (qrt (1 / 2))) ≤ 12 := by
      rw [div_le_iff₀ (sub_pos.mpr hr8_lt)]
      have h13 : 13 * Real.sqrt (qrt (1 / 2)) ≤ 12 := by
        have hpow8 : (13 * Real.sqrt (qrt (1 / 2))) ^ 8 ≤ (12 : ℝ) ^ 8 := by
          have hr8 : (Real.sqrt (qrt (1 / 2))) ^ 8 = 1 / 2 := by
            rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, Real.sq_sqrt (qrt_nonneg _), qrt_pow_four (by norm_num)]
          rw [mul_pow, hr8]; norm_num
        by_contra hlt; push Not at hlt
        linarith [pow_lt_pow_left₀ hlt (by norm_num) (by decide : 8 ≠ 0)]
      linarith
    have hhs144 : (∑ n ∈ Finset.range x, (n : ℝ) * Real.sqrt (qrt (1 / 2)) ^ (n + 1)) ≤ 144 := by
      refine (geom_deg2_le' (Real.sqrt_nonneg _) hr8_lt x).trans ?_
      have := pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) (sub_pos.mpr hr8_lt).le) hhs8 2
      norm_num at this; exact this
    refine (mul_le_mul_of_nonneg_left hhs144 (by positivity)).trans ?_
    have h8 : (2 ^ 20 * Real.sqrt ((qrt (1 / 2)) ^ (5516 - b) * (235 / 100 : ℝ) ^ 394) * 144) ^ 8 ≤
        (3 * (1 / (2 : ℝ) ^ e)) ^ 8 := by
      have hsq : (Real.sqrt ((qrt (1 / 2)) ^ (5516 - b) * (235 / 100 : ℝ) ^ 394)) ^ 8 =
          (1 / 2 : ℝ) ^ (5516 - b) * (235 / 100 : ℝ) ^ 1576 := by
        rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul,
            Real.sq_sqrt (mul_nonneg (pow_nonneg (qrt_nonneg _) _) (by positivity)),
            mul_pow, ← pow_mul, mul_comm (5516 - b) 4, pow_mul, qrt_pow_four (by norm_num), ← pow_mul]
      rw [mul_pow, mul_pow, hsq, mul_pow,
          show (1 / (2 : ℝ) ^ e) ^ 8 = ((2 : ℝ) ^ (8 * e))⁻¹ by rw [one_div_pow, ← pow_mul, mul_comm e 8, one_div]]
      have hpow_half : (1 / 2 : ℝ) ^ (5516 - b) ≤ (1 / 2 : ℝ) ^ (2148 + 8 * e) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hrat : (2 : ℝ) ^ 160 * 144 ^ 8 * (235 / 100 : ℝ) ^ 1576 ≤ 3 ^ 8 * (2 : ℝ) ^ 2148 := by
        have h : ((2 ^ 160 * 144 ^ 8 * 235 ^ 1576 : ℕ) : ℝ) ≤ ((3 ^ 8 * 2 ^ 2148 * 100 ^ 1576 : ℕ) : ℝ) :=
          Nat.cast_le.mpr cert_lf_case5_nat
        push_cast at h
        rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
        linarith
      calc ((2 : ℝ) ^ 20) ^ 8 * ((1 / 2 : ℝ) ^ (5516 - b) * (235 / 100 : ℝ) ^ 1576) * 144 ^ 8
          ≤ ((2 : ℝ) ^ 20) ^ 8 * ((1 / 2 : ℝ) ^ (2148 + 8 * e) * (235 / 100 : ℝ) ^ 1576) * 144 ^ 8 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpow_half (by positivity)) (by positivity)) (by positivity)
        _ = ((2 : ℝ) ^ 160 * 144 ^ 8 * (235 / 100 : ℝ) ^ 1576) / ((2 : ℝ) ^ 2148 * (2 : ℝ) ^ (8 * e)) := by
            rw [pow_add, one_div_pow, one_div_pow]; ring
        _ ≤ (3 ^ 8 * (2 : ℝ) ^ 2148) / ((2 : ℝ) ^ 2148 * (2 : ℝ) ^ (8 * e)) :=
            div_le_div_of_nonneg_right hrat (by positivity)
        _ = 3 ^ 8 * ((2 : ℝ) ^ (8 * e))⁻¹ := by
            have hne : (2 : ℝ) ^ 2148 ≠ 0 := by positivity
            field_simp
    by_contra hlt; push Not at hlt
    linarith [pow_lt_pow_left₀ hlt (by positivity) (by decide : 8 ≠ 0)]
  -- `r = 3 + loop`: `≤ (1 / 4) * (1 / 2^e)`
  have hr3l : 2 ^ 20 * Real.sqrt ((Real.sqrt (1 / 2)) ^ (5516 - b) * (Real.sqrt 40) ^ 394) *
      (∑ n ∈ Finset.range x, ((Nat.choose n 2 : ℕ) : ℝ) * qrt (1 / 2) ^ (n + 1)) ≤ (1 / 4 : ℝ) * (1 / (2 : ℝ) ^ e) := by
    have hhs4 : qrt (1 / 2) / (1 - qrt (1 / 2)) ≤ 6 := by
      rw [div_le_iff₀ (sub_pos.mpr hr4_lt)]
      have h7 : 7 * qrt (1 / 2) ≤ 6 := by
        have hpow4 : (7 * qrt (1 / 2)) ^ 4 ≤ (6 : ℝ) ^ 4 := by
          rw [mul_pow, qrt_pow_four (by norm_num)]; norm_num
        by_contra hlt; push Not at hlt
        linarith [pow_lt_pow_left₀ hlt (by norm_num) (by decide : 4 ≠ 0)]
      linarith
    have hhs216 : (∑ n ∈ Finset.range x, ((Nat.choose n 2 : ℕ) : ℝ) * qrt (1 / 2) ^ (n + 1)) ≤ 216 := by
      refine (geom_deg3_le' (qrt_nonneg _) hr4_lt x).trans ?_
      have := pow_le_pow_left₀ (div_nonneg (qrt_nonneg _) (sub_pos.mpr hr4_lt).le) hhs4 3
      norm_num at this; exact this
    refine (mul_le_mul_of_nonneg_left hhs216 (by positivity)).trans ?_
    have h4 : (2 ^ 20 * Real.sqrt ((Real.sqrt (1 / 2)) ^ (5516 - b) * (Real.sqrt 40) ^ 394) * 216) ^ 4 ≤
        ((1 / 4 : ℝ) * (1 / (2 : ℝ) ^ e)) ^ 4 := by
      have hsq : (Real.sqrt ((Real.sqrt (1 / 2)) ^ (5516 - b) * (Real.sqrt 40) ^ 394)) ^ 4 =
          (1 / 2 : ℝ) ^ (5516 - b) * (40 : ℝ) ^ 394 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
            Real.sq_sqrt (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (by positivity)),
            mul_pow, ← pow_mul, mul_comm (5516 - b) 2, pow_mul, Real.sq_sqrt (by norm_num),
            ← pow_mul, mul_comm 394 2, pow_mul, Real.sq_sqrt (by norm_num)]
      rw [mul_pow, mul_pow, hsq, mul_pow,
          show (1 / (2 : ℝ) ^ e) ^ 4 = ((2 : ℝ) ^ (4 * e))⁻¹ by rw [one_div_pow, ← pow_mul, mul_comm e 4, one_div]]
      have hpow_half : (1 / 2 : ℝ) ^ (5516 - b) ≤ (1 / 2 : ℝ) ^ (2288 + 4 * e) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hnat : (4 : ℝ) ^ 4 * ((2 : ℝ) ^ 20 * 216) ^ 4 * (40 : ℝ) ^ 394 ≤ (2 : ℝ) ^ 2288 := by
        have h : ((4 ^ 4 * (2 ^ 20 * 216) ^ 4 * 40 ^ 394 : ℕ) : ℝ) ≤ ((2 ^ 2288 : ℕ) : ℝ) :=
          Nat.cast_le.mpr cert_r3l_lf_40_nat
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h; exact h
      calc ((2 : ℝ) ^ 20) ^ 4 * ((1 / 2 : ℝ) ^ (5516 - b) * (40 : ℝ) ^ 394) * 216 ^ 4
          ≤ ((2 : ℝ) ^ 20) ^ 4 * ((1 / 2 : ℝ) ^ (2288 + 4 * e) * (40 : ℝ) ^ 394) * 216 ^ 4 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpow_half (by positivity)) (by positivity)) (by positivity)
        _ = (((2 : ℝ) ^ 20 * 216) ^ 4 * (40 : ℝ) ^ 394) / ((2 : ℝ) ^ 2288 * (2 : ℝ) ^ (4 * e)) := by
            rw [pow_add, one_div_pow, one_div_pow]; ring
        _ ≤ ((2 : ℝ) ^ 2288 / (4 : ℝ) ^ 4) / ((2 : ℝ) ^ 2288 * (2 : ℝ) ^ (4 * e)) :=
            div_le_div_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr (by linarith)) (by positivity)
        _ = (1 / 4 : ℝ) ^ 4 * ((2 : ℝ) ^ (4 * e))⁻¹ := by
            have hne : (2 : ℝ) ^ 2288 ≠ 0 := by positivity
            field_simp
    by_contra hlt; push Not at hlt
    linarith [pow_lt_pow_left₀ hlt (by positivity) (by decide : 4 ≠ 0)]
  unfold lfWidePotential
  have he_nn : 0 ≤ (1 / (2 : ℝ) ^ e) := by positivity
  linarith

end Circuit.FringeWide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
