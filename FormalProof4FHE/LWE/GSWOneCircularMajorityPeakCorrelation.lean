import FormalProof4FHE.LWE.GSWOneCircularMajorityCharacterCorrelation

/-! # A constant correlation with majority for a chosen character shift -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MajorityPeak
open Finset

open MajorityBasis (maj Degree bits)
open MajorityAgreement (sign)
open MajorityTransfer (Cube coefficient sigma)
open scoped ComplexConjugate

open MajorityCharacter (Wave waveAt orthogonal)

/-! ## A signed binomial sum detected by a first difference -/

section

noncomputable def side (m i : ℕ) : ℂ := if m < i then -1 else 1

noncomputable def step (n i : ℕ) : ℂ :=
  (2*(n.choose i:ℂ) - (n+1).choose i) * (n+1).choose i

theorem partial_sum (n k : ℕ) :
    ∑ i ∈ range (k+1), step n i = (n.choose k:ℂ)^2 := by
  induction k with
  | zero => simp [step]; norm_num
  | succ k ih =>
    rw [sum_range_succ,ih,step,Nat.choose_succ_succ]
    push_cast
    ring

theorem signed (m : ℕ) :
    (∑ i ∈ range (2*m+1+1), side m i * step (2*m) i) = 2 * (m.centralBinom:ℂ)^2 := by
  let T := range (2*m+1+1)
  have he : T.filter (fun i ↦ i < m+1) = range (m+1) := by
    ext i
    simp only [T,mem_filter,mem_range]
    omega
  have h (i : ℕ) : side m i * step (2*m) i =
      2 * (if i < m+1 then step (2*m) i else 0) - step (2*m) i := by
    by_cases hi : m < i
    · simp [side,hi,show ¬ i < m+1 by omega]
    simp [side,hi,show i < m+1 by omega]
    ring
  simp only [h,sum_sub_distrib,← mul_sum,← sum_filter]
  rw [he,partial_sum,partial_sum,Nat.choose_eq_zero_of_lt (by omega : 2*m < 2*m+1),
    Nat.centralBinom_eq_two_mul_choose]
  norm_num

theorem by_card (n : ℕ) (v : ℕ → ℂ) :
    (∑ x : Finset (Fin n), v x.card) =
      ∑ i ∈ range (n+1), v i * (n.choose i:ℂ) := by
  have h (x : Finset (Fin n)) (_ : x ∈ univ) : x.card ∈ range (n+1) := by
    rw [mem_range]
    exact Nat.lt_succ_of_le ((card_le_univ x).trans_eq (Fintype.card_fin _))
  rw [← sum_fiberwise_of_maps_to (g := fun x : Finset (Fin n) ↦ x.card) h]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← MajorityCharacter.layer, Nat.cast_sum, mul_sum, sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases he : x.card = i <;> simp [he]

theorem sign_eq (m : ℕ) (x : Finset (Fin (2*m+1))) : sigma x = side m x.card := by
  by_cases h : m < x.card <;> simp [side,MajorityTransfer.sigma,sign,maj,h]

theorem pairing (m : ℕ) :
    (∑ x : Finset (Fin (2*m+1)), sigma x *
      (2 * ((2*m).choose x.card:ℂ) - (2*m+1).choose x.card)) = 2 * (m.centralBinom:ℂ)^2 := by
  simp only [sign_eq]
  rw [by_card (2*m+1) (fun i ↦ side m i * (2 * ((2*m).choose i:ℂ) - (2*m+1).choose i))]
  simpa only [step,mul_assoc] using signed m

end

/-! ## An exact test of the majority coefficient -/

section
variable {m : ℕ} {Z : Type} [Fintype Z] [AddCommGroup Z] {f : Z → ℂ}
local notation "Block" => Finset (Fin (2*m+1))

noncomputable def kernel (m : ℕ) (u : ℂ) := (1-u)*(1+u)^(2*m)

theorem expand (n : ℕ) (u : ℂ) :
    (1+u)^n = ∑ x : Finset (Fin n), u^x.card := by
  simpa only [prod_const,card_univ,Fintype.card_fin,powerset_univ] using
    prod_one_add (f := fun _ : Fin n ↦ u) univ

theorem at_power (h : Wave m f) {a n : ℕ} (ha : a ≤ 2*m+1) (hn : n ≤ 2*m+1) :
    (𝔼 z, f z ^ a * conj ((1+f z)^n)) = (n.choose a:ℂ) := by
  simp only [expand n,map_sum,mul_sum,expect_sum_comm]
  conv_rhs => rw [← MajorityCharacter.layer,Nat.cast_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  have hx : x.card ≤ n := (card_le_univ x).trans_eq (Fintype.card_fin _)
  rw [orthogonal h ha (hx.trans hn)]
  split <;> norm_num

theorem norm_sq (h : Wave m f) {n : ℕ} (hn : n ≤ 2*m+1) :
    (𝔼 z, ‖(1+f z)^n‖^2) = n.centralBinom := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_expect,Complex.sq_norm,← Complex.mul_conj,Complex.ofReal_natCast]
  conv_lhs => arg 2; ext z; lhs; rw [expand]
  simp only [sum_mul,expect_sum_comm]
  have hx (x : Finset (Fin n)) : x.card ≤ 2*m+1 :=
    ((card_le_univ x).trans_eq (Fintype.card_fin _)).trans hn
  simp only [at_power h (hx _) hn]
  rw [by_card n (fun i ↦ (n.choose i:ℂ))]
  exact_mod_cast MajorityCharacter.square_sum n

theorem detect (h : Wave m f) (x : Block) :
    (𝔼 z, f z ^ x.card * conj (kernel m (f z))) =
      2*((2*m).choose x.card:ℂ) - (2*m+1).choose x.card := by
  have hu : x.card ≤ 2*m+1 := (card_le_univ x).trans_eq (Fintype.card_fin _)
  have he (u : ℂ) : kernel m u = 2*(1+u)^(2*m) - (1+u)^(2*m+1) := by
    rw [kernel,pow_succ]
    ring
  simp only [he,map_sub,map_mul,map_ofNat,mul_sub,mul_left_comm (f _ ^ _) 2,
    expect_sub_distrib,← mul_expect,at_power h hu (Nat.le_succ _),at_power h hu le_rfl]

theorem paired (h : Wave m f) :
    (𝔼 z, (∑ x : Block, f z ^ x.card * sigma x) * conj (kernel m (f z))) =
      2*(m.centralBinom:ℂ)^2 := by
  simp only [sum_mul,expect_sum_comm]
  refine Eq.trans ?_ (pairing m)
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [mul_comm (f _ ^ _) (sigma x),mul_assoc,← mul_expect,detect h]

end

/-! ## A bound on the mean absolute kernel -/

section

theorem cauchy {Y : Type} [Fintype Y] (u v : Y → ℝ) :
    (𝔼 y, u y * v y)^2 ≤ (𝔼 y, u y^2) * (𝔼 y, v y^2) := by
  simp only [Fintype.expect_eq_sum_div_card,div_pow,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ _ _) (by positivity)

theorem identity (m : ℕ) (u : ℂ) (hu : ‖u‖ = 1) :
    ‖(1-u)*(1+u)^m‖^2 = 4 * ‖(1+u)^m‖^2 - ‖(1+u)^(m+1)‖^2 := by
  have he : ‖1-u‖^2 = 4 - ‖1+u‖^2 := by
    have ht : Complex.normSq u = 1 := by rw [← Complex.sq_norm,hu,one_pow]
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_sub,Complex.normSq_add,ht,
      Complex.normSq_one]
    ring
  rw [pow_succ (1+u) m,norm_mul,norm_mul,mul_pow,mul_pow,he]
  ring

section
variable {m : ℕ} {Z : Type} [Fintype Z] [AddCommGroup Z] {f : Z → ℂ}
local notation "Block" => Finset (Fin (2*m+1))

theorem diff_sq (h : Wave m f) :
    ((m:ℝ)+1) * (𝔼 z, ‖(1-f z)*(1+f z)^m‖^2) = 2 * m.centralBinom := by
  simp only [identity _ _ (h.unit _),expect_sub_distrib,← mul_expect,
    norm_sq h (show m ≤ 2*m+1 by omega), norm_sq h (show m+1 ≤ 2*m+1 by omega)]
  have ha : ((m:ℝ)+1) * (m+1).centralBinom = 2*(2*(m:ℝ)+1)*m.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  linarith only [ha]

theorem weight (h : Wave m f) :
    ((m:ℝ)+1) * (𝔼 z, ‖kernel m (f z)‖)^2 ≤ 2 * (m.centralBinom:ℝ)^2 := by
  have he (u : ℂ) : ‖kernel m u‖ = ‖(1-u)*(1+u)^m‖ * ‖(1+u)^m‖ := by
    rw [kernel,two_mul,pow_add,← mul_assoc,norm_mul]
  simp only [he]
  refine (mul_le_mul_of_nonneg_left (cauchy _ _) (by positivity)).trans ?_
  rw [← mul_assoc,diff_sq h,norm_sq h (show m ≤ 2*m+1 by omega)]
  exact le_of_eq (by ring)

omit [Fintype Z] [AddCommGroup Z] in
theorem total (f : Z → ℂ) (z : Z) :
    ‖∑ x : Block, f z ^ x.card * sigma x‖ = 2 * 4^m * ‖coefficient (waveAt m f z)‖ := by
  have hs : (2:ℝ)^(2*m+1) = 2*4^m := by rw [pow_succ,pow_mul]; norm_num; ring
  rw [coefficient,Fintype.expect_eq_sum_div_card,Fintype.card_finset,Fintype.card_fin,
    norm_div,norm_natCast]
  simp only [waveAt,Nat.cast_pow,Nat.cast_ofNat,hs]
  field_simp

theorem detect_norm (h : Wave m f) {v : ℝ} (hv : ∀ z, ‖coefficient (waveAt m f z)‖ ≤ v) :
    (m.centralBinom:ℝ)^2 ≤ 4^m * v * (𝔼 z, ‖kernel m (f z)‖) := by
  have hs := PhasePacking.norm_average
    (fun z ↦ (∑ x : Block, f z ^ x.card * sigma x) * conj (kernel m (f z)))
  rw [paired h,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,norm_pow,norm_natCast] at hs
  have he : 2 * (m.centralBinom:ℝ)^2 ≤
      2 * 4^m * v * (𝔼 z, ‖kernel m (f z)‖) := by
    refine hs.trans ?_
    rw [mul_expect]
    refine expect_le_expect fun z _ ↦ ?_
    rw [norm_mul,Complex.norm_conj,total]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hv z) (by positivity)) (norm_nonneg _)
  linarith only [he]

end

end

/-! ## A constant majority coefficient for one shift -/

section
variable {m t r d : ℕ}
local notation "K" => ZMod 2
local notation "Block" => Finset (Fin (2*m+1))
local notation "Point" => Cube m t
local notation "α₀" => MajorityAgreement.rate d m

variable {Z : Type} [Fintype Z] [AddCommGroup Z] {f : Z → ℂ}

theorem select (h : Wave m f) :
    ∃ z, 1/3 ≤ ‖coefficient (waveAt m f z)‖ := by
  by_contra! hn
  let a := (m.centralBinom:ℝ)
  let b := (𝔼 z, ‖kernel m (f z)‖)
  have ha : 0 < a := by unfold a; exact_mod_cast Nat.centralBinom_pos m
  have he : 3 * a^2 ≤ 4^m * b := by
    have ht : a^2 ≤ 4^m * (1/3) * b := detect_norm h (fun z ↦ (hn z).le)
    linarith only [ht]
  have hl : ((4:ℝ)^m)^2 ≤ (4*(m:ℝ)+1)*a^2 := by
    unfold a
    exact_mod_cast MajorityAgreement.central_lower m
  have hb : ((m:ℝ)+1)*b^2 ≤ 2*a^2 := weight h
  have ne : 9*((m:ℝ)+1)*a^4 ≤ 2*(4*(m:ℝ)+1)*a^4 := by
    calc
      _ = ((m:ℝ)+1)*(3*a^2)^2 := by ring
      _ ≤ ((m:ℝ)+1)*(4^m*b)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) he _) (by positivity)
      _ = ((4:ℝ)^m)^2*(((m:ℝ)+1)*b^2) := by ring
      _ ≤ (4*(m:ℝ)+1)*a^2*(2*a^2) := mul_le_mul hl hb (by positivity) (by positivity)
      _ = _ := by ring
  have hh := le_of_mul_le_mul_right ne (by positivity)
  linarith

def Fits (d m : ℕ) := (48*d)^2 ≤ m+1

noncomputable def factor : ℝ := 35/36

theorem close (hs : Fits d m) : 4*α₀ ≤ 1/3 := by
  have h : (48*(d:ℝ))^2 ≤ (m:ℝ)+1 := by exact_mod_cast hs
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by norm_num)
  apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ)+1 by positivity)
  linarith only [h,MajorityAgreement.estimate d m]

theorem decay (φ : Block → ℂ) (h : ∀ x, ‖φ x‖ = 1)
    (hc : 1/3 ≤ ‖coefficient φ‖) (hs : Fits d m) :
    MajorityTransfer.cost φ (coefficient φ) d ≤ factor := by
  refine (MajorityTransfer.saving φ h ((close hs).trans hc)).trans ?_
  unfold factor
  linarith only [pow_le_pow_left₀ (by norm_num) hc 2]

theorem uniform (h : Wave m f) (hs : Fits d m) :
    ∃ z : Z, ∀ P : (Point) → K, Degree (bits m t) d P →
      ‖𝔼 X : Point, (∏ i, f z ^ (X i).card) * (sign (P X) : ℂ)‖ ≤ factor ^ t := by
  obtain ⟨z,hz⟩ := select h
  refine ⟨z,fun P hp ↦ ?_⟩
  refine (MajorityTransfer.transfer (waveAt m f z) (coefficient (waveAt m f z)) hp).trans ?_
  exact pow_le_pow_left₀ (MajorityTransfer.nonneg _ _ _)
    (decay _ (fun x ↦ by simp [waveAt,norm_pow,h.unit]) hz hs) _

end

end FormalProof4FHE.LWE.GSWOneCircular.MajorityPeak
