import FormalProof4FHE.LWE.GSWOneCircularMajorityTransferTransfer

/-! # Choosing an additive character shift using the Hamming weight distribution -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MajorityCharacter
open Finset

open MajorityBasis (maj Degree bits)
open MajorityAgreement (sign)
open MajorityTransfer (Cube Fits coefficient sigma factor)
open scoped ComplexConjugate

/-! ## Collision probability of two independent Hamming weights -/

section
variable {n : ℕ}
local notation "Sub" => Finset (Fin n)

theorem layer (r : ℕ) :
    (∑ x : Sub, if x.card = r then (1:ℕ) else 0) = n.choose r := by
  rw [sum_boole,Nat.cast_id,← Fintype.card_subtype,Fintype.card_finset_len,Fintype.card_fin]

theorem square_sum (n : ℕ) : (∑ i ∈ range (n+1), n.choose i * n.choose i) =
    n.centralBinom := by
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ n.choose i * n.choose j)]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [Nat.choose_symm (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem pairs (n : ℕ) :
    (∑ x : Finset (Fin n), ∑ y : Finset (Fin n), if y.card = x.card then (1:ℕ) else 0) =
      n.centralBinom := by
  simp only [layer]
  rw [← square_sum]
  have h (x : Finset (Fin n)) (_ : x ∈ univ) : x.card ∈ range (n+1) := by
    rw [mem_range]
    exact Nat.lt_succ_of_le ((card_le_univ x).trans_eq (Fintype.card_fin _))
  rw [← sum_fiberwise_of_maps_to (g := fun x : Finset (Fin n) ↦ x.card) h]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_filter]
  conv_rhs => lhs; rw [← layer]
  rw [sum_mul]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases he : x.card = i <;> simp [he]

theorem collision (n : ℕ) :
    (𝔼 x : Finset (Fin n), 𝔼 y : Finset (Fin n), if y.card = x.card then (1:ℝ) else 0) =
      (n.centralBinom : ℝ)/4^n := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_finset,Fintype.card_fin,
    ← sum_div]
  rw [← div_mul_eq_div_div]
  have he : (2:ℝ)^n * 2^n = 4^n := by rw [← mul_pow]; norm_num
  push_cast
  rw [he]
  congr 1
  exact_mod_cast pairs n

end

/-! ## Orthogonality of the first powers of a finite character -/

section

variable {Z : Type} [Fintype Z]

theorem conjugate (f : Z → ℂ) : conj (𝔼 z, f z) = 𝔼 z, conj (f z) := by
  apply Complex.ext
  · simp only [Complex.conj_re,Complex.re_expect]
  simp only [Complex.conj_im,Complex.im_expect,expect_neg_distrib]

theorem unit (u : ℂ) (h : ‖u‖ = 1) : u * conj u = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h,one_pow,Complex.ofReal_one]

theorem from_shift [AddCommGroup Z] (f : Z → ℂ) (hf : ∀ z w, f (z+w) = f z * f w)
    {w : Z} (hw : f w ≠ 1) : (𝔼 z, f z) = 0 := by
  have he : (𝔼 z, f z) = (𝔼 z, f z) * f w := by
    rw [expect_mul]
    exact (Fintype.expect_equiv (Equiv.addRight w) _ f (fun z ↦ (hf z w).symm)).symm
  have hh : (𝔼 z, f z) * (f w - 1) = 0 := by rw [mul_sub,mul_one,← he,sub_self]
  exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hw)

structure Wave (m : ℕ) [AddCommGroup Z] (f : Z → ℂ) : Prop where
  unit : ∀ z, ‖f z‖ = 1
  add : ∀ z w, f (z+w) = f z * f w
  order : ∀ i, 0 < i → i ≤ 2*m+1 → ∃ z, f z ^ i ≠ 1

variable [AddCommGroup Z] {f : Z → ℂ} {m : ℕ}

theorem orthogonal (h : Wave m f) {i j : ℕ} (hi : i ≤ 2*m+1) (hj : j ≤ 2*m+1) :
    (𝔼 z, f z ^ i * conj (f z ^ j)) = if j = i then 1 else 0 := by
  by_cases he : j = i
  · subst j
    have hu (z : Z) := unit (f z ^ i) (by rw [norm_pow,h.unit,one_pow])
    simp only [hu,expect_const univ_nonempty,↓reduceIte]
  rw [ite_eq_right he]
  let g := fun z ↦ f z ^ i * conj (f z ^ j)
  have hg (z w : Z) : g (z+w) = g z * g w := by
    simp only [g,h.add,mul_pow,map_mul]
    ring
  have diff {a b : ℕ} (ha : a ≤ 2*m+1) (hab : b < a) :
      ∃ z, f z ^ a ≠ f z ^ b := by
    obtain ⟨z,hz⟩ := h.order (a-b) (by omega) (by omega)
    have hn : f z ≠ 0 := by intro h₀; have := h.unit z; simp [h₀] at this
    refine ⟨z,fun he ↦ hz (mul_right_cancel₀ (pow_ne_zero b hn) ?_)⟩
    rw [← pow_add,Nat.sub_add_cancel hab.le,he,one_mul]
  obtain ⟨z,hz⟩ : ∃ z, f z ^ i ≠ f z ^ j := by
    rcases lt_or_gt_of_ne he with h₁|h₁
    · exact diff hi h₁
    obtain ⟨z,hz⟩ := diff hj h₁
    exact ⟨z,hz.symm⟩
  refine from_shift g hg (w := z) (fun hh ↦ hz ?_)
  have hu := unit (f z ^ j) (by rw [norm_pow,h.unit,one_pow])
  unfold g at hh
  have hs := congrArg (· * f z ^ j) hh
  rwa [mul_assoc,mul_comm (conj _),hu,mul_one,one_mul] at hs

end

/-! ## Exact second moment of the signed Hamming weight phase -/

section
variable {m t r d : ℕ}
local notation "Block" => Finset (Fin (2*m+1))

variable {Z : Type} [Fintype Z] [AddCommGroup Z] {f : Z → ℂ}

def waveAt (m : ℕ) (f : Z → ℂ) (z : Z) (x : Finset (Fin (2*m+1))) := f z ^ x.card

theorem point (h : Wave m f) (x y : Block) :
    (𝔼 z, (waveAt m f z x * sigma x) * conj (waveAt m f z y * sigma y)) =
      if y.card = x.card then 1 else 0 := by
  have he (z : Z) : (waveAt m f z x * sigma x) * conj (waveAt m f z y * sigma y) =
      (f z ^ x.card * conj (f z ^ y.card)) * (sigma x * conj (sigma y)) := by
    rw [waveAt,waveAt,map_mul]
    ring
  have hf (a : Block) : a.card ≤ 2*m+1 := by
    simpa only [Fintype.card_fin] using card_le_univ a
  simp only [he,← expect_mul,orthogonal h (hf x) (hf y)]
  by_cases hh : y.card = x.card
  · have hu : sigma y = sigma x := by simp only [MajorityTransfer.sigma,maj,hh]
    rw [ite_eq_left hh,one_mul,hu,unit _ (MajorityTransfer.sigma_norm _)]
  rw [ite_eq_right hh,zero_mul]

omit [Fintype Z] [AddCommGroup Z] in
theorem expand (f : Z → ℂ) (m : ℕ) (z : Z) :
    ((‖coefficient (waveAt m f z)‖^2:ℝ) : ℂ) =
      𝔼 x : Finset (Fin (2*m+1)), 𝔼 y : Finset (Fin (2*m+1)),
        waveAt m f z x * sigma x * conj (waveAt m f z y * sigma y) := by
  rw [Complex.sq_norm,← Complex.mul_conj,coefficient,conjugate,expect_mul]
  exact expect_congr rfl fun x _ ↦ mul_expect _ _ _

theorem second (h : Wave m f) :
    (𝔼 z, ‖coefficient (waveAt m f z)‖ ^ 2) =
      ((2*m+1).centralBinom : ℝ) / 4^(2*m+1) := by
  apply Complex.ofReal_injective
  rw [← collision,Complex.ofReal_expect]
  simp only [expand]
  rw [expect_comm,Complex.ofReal_expect]
  refine expect_congr rfl fun x _ ↦ ?_
  rw [expect_comm,Complex.ofReal_expect]
  refine expect_congr rfl fun y _ ↦ ?_
  simp only [point h,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero]

end

/-! ## A single mask shift works for every bounded-degree polynomial -/

section
variable {m t r d : ℕ}
local notation "K" => ZMod 2
local notation "Point" => Cube m t

variable {Z : Type} [Fintype Z] [AddCommGroup Z] {f : Z → ℂ}

theorem lower (n : ℕ) :
    1 ≤ (4*(n:ℝ)+1) * ((n.centralBinom : ℝ) / 4^n)^2 := by
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast MajorityAgreement.central_lower n

theorem select (h : Wave m f) :
    ∃ z : Z, 1 ≤ (8*(m:ℝ)+5) * ‖coefficient (waveAt m f z)‖^4 := by
  obtain ⟨z,_,hz⟩ := exists_max_image univ
    (fun z ↦ ‖coefficient (waveAt m f z)‖ ^ 2) univ_nonempty
  have he := expect_le univ_nonempty hz
  rw [second h] at he
  have hb := lower (2*m+1)
  refine ⟨z,hb.trans ?_⟩
  rw [show 4*((2*m+1:ℕ):ℝ)+1 = 8*(m:ℝ)+5 by push_cast; ring]
  rw [show ‖coefficient (waveAt m f z)‖^4 = (‖coefficient (waveAt m f z)‖^2)^2 by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he _) (by positivity)

theorem uniform (h : Wave m f) (hs : Fits d m) :
    ∃ z : Z, ∀ P : (Point) → K, Degree (bits m t) d P →
      ‖𝔼 X : Point, (∏ i, f z ^ (X i).card) * (sign (P X) : ℂ)‖ ≤ factor m ^ t := by
  obtain ⟨z,hz⟩ := select h
  refine ⟨z,fun P hp ↦ ?_⟩
  exact MajorityTransfer.correlation (waveAt m f z)
    (fun x ↦ by simp [waveAt,norm_pow,h.unit]) hs hz hp

end

end FormalProof4FHE.LWE.GSWOneCircular.MajorityCharacter
