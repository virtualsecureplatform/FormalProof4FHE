import FormalProof4FHE.LWE.GSWOneCircularMajorityCharacterCorrelation
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! # A response shift bound for polynomial tests on uniform masks -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CharacterShift
open Finset

open MajorityBasis (Degree bits)
open MajorityAgreement (sign)
open MajorityTransfer (Cube Fits factor)
open MajorityCharacter (Wave)

/-! ## Cyclic characters and their small powers -/

section
variable {q m : ℕ} [NeZero q]
local notation "R" => ZMod q

noncomputable def chi (u x : R) : ℂ := ZMod.stdAddChar (u*x)

theorem add (u x y : R) : chi u (x+y) = chi u x * chi u y := by
  simp only [chi,mul_add,AddChar.map_add_eq_mul]

theorem zero (u : R) : chi u 0 = 1 := by
  rw [chi,mul_zero,AddChar.map_zero_eq_one]

theorem unit (u x : R) : ‖chi u x‖ = 1 := by
  rw [chi,ZMod.stdAddChar_apply,Circle.norm_coe]

theorem orthogonal (x y : R) :
    (𝔼 u : R, chi u (x-y)) = if x = y then 1 else 0 := by
  by_cases he : x = y
  · simp only [he,sub_self,zero,expect_const univ_nonempty,↓reduceIte]
  rw [ite_eq_right he]
  refine MajorityCharacter.from_shift _ (fun z w ↦ ?_) (w := 1) ?_
  · simp only [chi,add_mul,AddChar.map_add_eq_mul]
  intro h
  apply he
  apply sub_eq_zero.mp
  apply ZMod.injective_stdAddChar
  rw [AddChar.map_zero_eq_one]
  rwa [chi,one_mul] at h

theorem wave {w L : ℕ} (hq : q = 2^w) (hL : 2*m+1 ≤ L)
    {u : R} (hu : u * 2^L ≠ 0) : Wave m (chi u) := by
  refine ⟨unit u,add u,fun i hi hil ↦ ⟨1, fun he ↦ hu ?_⟩⟩
  have hd : addOrderOf u ∣ i := by
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    apply ZMod.injective_stdAddChar
    rw [AddChar.map_nsmul_eq_pow,AddChar.map_zero_eq_one]
    rwa [chi,mul_one] at he
  have hdq : addOrderOf u ∣ q := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  have hdq' : addOrderOf u ∣ 2^w := hdq.trans (dvd_of_eq hq)
  obtain ⟨b,_,hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdq'
  have hbl : b ≤ L := Nat.lt_two_pow_self.le.trans
    ((le_of_eq hb.symm).trans ((Nat.le_of_dvd hi hd).trans (hil.trans hL)))
  have hz : addOrderOf u ∣ 2^L := by rw [hb]; exact pow_dvd_pow 2 hbl
  rw [addOrderOf_dvd_iff_nsmul_eq_zero,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at hz
  rwa [mul_comm]

end

/-! ## Fourier expansion with a fixed mask and response test -/

section
variable {q m : ℕ} [NeZero q]
local notation "R" => ZMod q
variable {A : Type} [Fintype A]

noncomputable def amp (T : A → R) (F : A → R → ℝ) (c u : R) : ℂ :=
  𝔼 a, (F a c : ℂ) * chi u (T a)

def Thin (m : ℕ) (ε : ℝ) (T : A → R) (F : A → R → ℝ) : Prop :=
  ∀ c u, Wave m (chi u) → ‖amp T F c u‖ ≤ ε

theorem entry (T : A → R) (F : A → R → ℝ) (z c : R) :
    (𝔼 u, amp T F c u * chi u (z-c)) =
      𝔼 a, if T a + z = c then (F a c : ℂ) else 0 := by
  simp only [amp,expect_mul]
  rw [expect_comm]
  refine expect_congr rfl fun a _ ↦ ?_
  simp only [mul_assoc,← add,← add_sub_assoc,← mul_expect,orthogonal]
  split <;> simp

theorem expansion (T : A → R) (F : A → R → ℝ) (z : R) :
    ((𝔼 a, F a (T a + z) : ℝ) : ℂ) = ∑ c, 𝔼 u, amp T F c u * chi u (z-c) := by
  simp only [entry]
  rw [← expect_sum_comm,Complex.ofReal_expect]
  refine expect_congr rfl fun a _ ↦ ?_
  simp

end

/-! ## Bounding the character coefficients by permuting uniform masks -/

section
variable {q m : ℕ} [NeZero q]
local notation "R" => ZMod q
variable {A : Type} [Fintype A]

variable {t d : ℕ}
local notation "Point" => Cube m t

theorem factor_nonneg (m : ℕ) : 0 ≤ factor m := by
  rw [MajorityTransfer.factor,sub_nonneg,div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) m]

theorem weight (u z : R) (X : Point) :
    chi u (∑ i, (X i).card • z) = ∏ i, chi u z ^ (X i).card := by
  induction (univ : Finset (Fin t)) using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty,zero]
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi,add,ih]
    simp only [chi,mul_smul_comm,AddChar.map_nsmul_eq_pow]

theorem thin [Nonempty A] (hs : Fits d m) (T : A → R) (F : A → R → ℝ)
    (e : R → Point → Equiv.Perm A)
    (hT : ∀ z X a, T (e z X a) = T a + ∑ i, (X i).card • z)
    (hF : ∀ z a c, ∃ P : Point → ZMod 2, Degree (bits m t) d P ∧
      ∀ X, F (e z X a) c = sign (P X)) :
    Thin m (factor m ^ t) T F := by
  intro c u hu
  obtain ⟨z,hz⟩ := MajorityCharacter.uniform (t := t) hu hs
  let g (a : A) := (F a c : ℂ) * chi u (T a)
  have hh (X : Point) : (𝔼 a, g (e z X a)) = amp T F c u :=
    Fintype.expect_equiv (e z X) _ g (fun _ ↦ rfl)
  have he : amp T F c u = 𝔼 a, 𝔼 X, g (e z X a) := by
    rw [expect_comm]
    simp only [hh,expect_const univ_nonempty]
  rw [he]
  apply (PhasePacking.norm_average _).trans
  refine expect_le univ_nonempty fun a _ ↦ ?_
  obtain ⟨P,hp,hE⟩ := hF z a c
  have hpw (X : Point) : g (e z X a) = chi u (T a) *
      ((∏ i, chi u z ^ (X i).card) * (sign (P X) : ℂ)) := by
    simp only [g,hE,hT,add,weight]
    ring
  simp only [hpw,← mul_expect,norm_mul,unit,one_mul]
  exact hz P hp

end

/-! ## Comparing response shifts divisible by a power of two -/

section
variable {q m : ℕ} [NeZero q]
local notation "R" => ZMod q
variable {A : Type} [Fintype A]

variable {T : A → ZMod q} {F : A → ZMod q → ℝ} {w L : ℕ} {ε : ℝ}

theorem frequency (hq : q = 2^w) (hL : 2*m+1 ≤ L)
    (hε : 0 ≤ ε) (h : Thin m ε T F) (v z c u : R) :
    ‖amp T F c u * chi u (z + 2^L*v - c) -
      amp T F c u * chi u (z - c)‖ ≤ 2*ε := by
  by_cases he : u * 2^L = 0
  · have hz : chi u (2^L*v) = 1 := by
      rw [chi,← mul_assoc,he,zero_mul,AddChar.map_zero_eq_one]
    rw [show z+2^L*v-c = z-c+2^L*v by ring,add,hz,mul_one,sub_self,norm_zero]
    positivity
  have h0 := h c u (wave hq hL he)
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,unit,unit,mul_one,two_mul]
  exact add_le_add h0 h0

theorem shift (hq : q = 2^w) (hL : 2*m+1 ≤ L)
    (hε : 0 ≤ ε) (h : Thin m ε T F) (v z : R) :
    |(𝔼 a, F a (T a + (z+2^L*v))) - 𝔼 a, F a (T a+z)| ≤ (q:ℝ)*(2*ε) := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,expansion,expansion,
    ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have hcard : (q:ℝ)*(2*ε) = ∑ _ : R, 2*ε := by
    rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  rw [hcard]
  refine sum_le_sum fun c _ ↦ ?_
  rw [← expect_sub_distrib]
  exact (PhasePacking.norm_average _).trans
    (expect_le univ_nonempty fun u _ ↦ frequency hq hL hε h v z c u)

end

end FormalProof4FHE.LWE.GSWOneCircular.CharacterShift
