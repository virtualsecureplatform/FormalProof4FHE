import FormalProof4FHE.LWE.GSWOneCircularMajorityTransferBlocks

/-! # A correlation bound from the majority coefficient of a complex factor -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MajorityTransfer
open Finset

open MajorityBasis (Degree bits)
open MajorityAgreement (sign)

/-! ## Transfer from majorities to products of complex-valued factors

This is an inductive form of the complex remainder argument of Xin Li,
arXiv:2612.35847v1, Lemma 6.8. We keep both groups of blocks explicit. -/

section
variable {m t r d : ℕ}
local notation "K" => ZMod 2
local notation "Block" => Finset (Fin (2*m+1))
local notation "Point" => Cube m t
local notation "Space" => Cube m t × Cube m r
local notation "α₀" => MajorityAgreement.rate d m

theorem bound (φ : Block → ℂ) (c : ℂ) {f : (Space) → K}
    (hf : Degree (both m t r) d f) :
    ‖mixed φ f‖ ≤ cost φ c d ^ t * α₀ ^ r := by
  induction t generalizing r with
  | zero =>
    rw [pow_zero,one_mul]
    exact endpoint φ hf
  | succ t ih =>
    rw [expansion φ c f]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have h₁ := mul_le_mul_of_nonneg_left (ih (move_degree hf)) (norm_nonneg c)
    have h₂ : ‖𝔼 z, residue φ c z * mixed φ (fun w ↦ f (freeze z w))‖ ≤
        𝔼 z, ‖residue φ c z‖ * (cost φ c d ^ t * α₀ ^ r) :=
      (PhasePacking.norm_average (fun z ↦ residue φ c z *
      mixed φ (fun w ↦ f (freeze z w)))).trans
      (expect_le_expect fun z _ ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (ih (freeze_degree hf z)) (norm_nonneg _))
    refine (add_le_add h₁ h₂).trans ?_
    rw [← expect_mul]
    unfold cost
    exact le_of_eq (by ring)

theorem transfer (φ : Block → ℂ) (c : ℂ) {f : (Point) → K}
    (hf : Degree (bits m t) d f) :
    ‖𝔼 X, (∏ i, φ (X i)) * (sign (f X) : ℂ)‖ ≤ cost φ c d ^ t := by
  have hh : Degree (both m t 0) d (fun w ↦ f w.1) := by
    refine MajorityBasis.subst hf (fun w : Cube m t × Cube m 0 ↦ w.1) ?_
    rintro _ ⟨i,j,rfl⟩
    exact .var (.inl ⟨i,j,rfl⟩)
  simpa only [mixed,Fintype.prod_empty,mul_one,Finset.expect_const univ_nonempty,
    pow_zero] using bound φ c hh

end

/-! ## The majority coefficient gives a quadratic improvement -/

section
variable {m t r d : ℕ}
local notation "Block" => Finset (Fin (2*m+1))
local notation "α₀" => MajorityAgreement.rate d m

noncomputable def coefficient (φ : Block → ℂ) := 𝔼 z, φ z * sigma z

theorem sigma_norm (z : Block) : ‖sigma z‖ = 1 := by
  simp only [sigma,Complex.norm_real,Real.norm_eq_abs,sign]
  split <;> simp

theorem sigma_mul (z : Block) : sigma z * sigma z = 1 := by
  simp only [sigma,← Complex.ofReal_mul,MajorityAgreement.sign_mul,↓reduceIte]
  norm_num

theorem residual_sq (φ : Block → ℂ) (h : ∀ z, ‖φ z‖ = 1) (c : ℂ) (z : Block) :
    ‖residue φ c z‖^2 = 1 + ‖c‖^2 - 2 * (φ z * sigma z * (starRingEnd ℂ) c).re := by
  have hh : residue φ c z * sigma z = φ z * sigma z - c := by
    rw [residue,sub_mul,mul_assoc,sigma_mul,mul_one]
  have hn : ‖residue φ c z‖ = ‖φ z * sigma z - c‖ := by
    rw [← hh,norm_mul,sigma_norm,mul_one]
  rw [hn,Complex.sq_norm,Complex.normSq_sub,← Complex.sq_norm,← Complex.sq_norm,
    norm_mul,h,sigma_norm,one_mul,one_pow]

theorem mean_sq (φ : Block → ℂ) (h : ∀ z, ‖φ z‖ = 1) :
    (𝔼 z, ‖residue φ (coefficient φ) z‖ ^ 2) = 1 - ‖coefficient φ‖ ^ 2 := by
  simp only [residual_sq φ h,expect_sub_distrib,expect_const univ_nonempty,
    ← mul_expect,← Complex.re_expect,← expect_mul]
  change 1 + ‖coefficient φ‖ ^ 2 - 2 *
    (coefficient φ * (starRingEnd ℂ) (coefficient φ)).re = _
  rw [Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
  ring

theorem remainder (φ : Block → ℂ) (h : ∀ z, ‖φ z‖ = 1) :
    (𝔼 z, ‖residue φ (coefficient φ) z‖) ≤ 1 - ‖coefficient φ‖^2 / 2 := by
  let g := fun z ↦ ‖residue φ (coefficient φ) z‖
  have hb : (𝔼 z, 2*g z) ≤ 𝔼 z, (1 + g z ^ 2) :=
    expect_le_expect fun z _ ↦ by nlinarith [sq_nonneg (g z - 1)]
  unfold g at hb
  rw [← mul_expect,expect_add_distrib,expect_const univ_nonempty,mean_sq φ h] at hb
  linarith only [hb]

theorem saving (φ : Block → ℂ) (h : ∀ z, ‖φ z‖ = 1)
    (ha : 4*α₀ ≤ ‖coefficient φ‖) :
    cost φ (coefficient φ) d ≤ 1 - ‖coefficient φ‖^2/4 := by
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left ha (norm_nonneg (coefficient φ)),remainder φ h]

end

/-! ## An explicit decay factor from a fourth moment lower bound -/

section
variable {m t r d : ℕ}
local notation "K" => ZMod 2
local notation "Block" => Finset (Fin (2*m+1))
local notation "Point" => Cube m t
local notation "α₀" => MajorityAgreement.rate d m

def Fits (d m : ℕ) := (1024*d^2)^2 ≤ m+1
noncomputable def factor (m : ℕ) : ℝ := 1 - 1/(4*(8*(m:ℝ)+5))

theorem close (h : Fits d m) {v : ℝ} (hv : 0 ≤ v) (hl : 1 ≤ (8*(m:ℝ)+5)*v^4) :
    4*α₀ ≤ v := by
  have h₀ : ((1024:ℝ)*(d:ℝ)^2)^2 ≤ (m:ℝ)+1 := by exact_mod_cast h
  have h₁ : ((m:ℝ)+1) * (4*α₀)^2 ≤ 256*(d:ℝ)^2 := by
    linarith only [MajorityAgreement.estimate d m]
  have h₂ : ((m:ℝ)+1)^2 * (4*α₀)^4 ≤ (256*(d:ℝ)^2)^2 := by
    convert pow_le_pow_left₀ (by positivity) h₁ 2 using 1
    ring
  have h₃ : (8*(m:ℝ)+5)*(4*α₀)^4 ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (m:ℝ)+1 by positivity)
    have hx : ((m:ℝ)+1)*(8*(m:ℝ)+5) ≤ 16*((m:ℝ)+1)^2 := by nlinarith
    linarith only [h₀,h₂,mul_le_mul_of_nonneg_right hx (show 0 ≤ (4*α₀)^4 by positivity)]
  have h₄ := le_of_mul_le_mul_left (h₃.trans hl) (by positivity)
  exact le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) hv h₄

theorem decay (φ : Block → ℂ) (h : ∀ z, ‖φ z‖ = 1) (hs : Fits d m)
    (hh : 1 ≤ (8*(m:ℝ)+5)*‖coefficient φ‖^4) :
    cost φ (coefficient φ) d ≤ factor m := by
  have hc : ‖coefficient φ‖ ≤ 1 := by
    exact (PhasePacking.norm_average _).trans
      (expect_le univ_nonempty fun z _ ↦ by rw [norm_mul,h,sigma_norm,one_mul])
  have hv := pow_le_pow_of_le_one (norm_nonneg _) hc (by decide : 2 ≤ 4)
  refine (saving φ h (close hs (norm_nonneg _) hh)).trans ?_
  unfold factor
  apply sub_le_sub_left
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hh,mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ 8*(m:ℝ)+5 by positivity)]

theorem correlation (φ : Block → ℂ) (h : ∀ z, ‖φ z‖ = 1) (hs : Fits d m)
    (hh : 1 ≤ (8*(m:ℝ)+5)*‖coefficient φ‖^4)
    {f : (Point) → K} (hf : Degree (bits m t) d f) :
    ‖𝔼 X, (∏ i, φ (X i)) * (sign (f X) : ℂ)‖ ≤ factor m ^ t :=
  (transfer φ (coefficient φ) hf).trans
    (pow_le_pow_left₀ (nonneg φ _ _) (decay φ h hs hh) _)

end

end FormalProof4FHE.LWE.GSWOneCircular.MajorityTransfer
