import FormalProof4FHE.LWE.GSWOneCircularMajorityPeakCorrelation
import FormalProof4FHE.LWE.GSWOneCircularCharacterShiftComparison

/-! # A short cycle of characters for each response digit -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.DigitWindow
open Finset

open MajorityBasis (Degree bits)
open MajorityAgreement (sign)
open MajorityTransfer (Cube)
open scoped ComplexConjugate
open MajorityCharacter (Wave)

open MajorityPeak (Fits factor)
open CharacterShift (chi)

/-! ## Fourier comparison on one short cycle -/

section
variable {q m n L w t d : ℕ} [NeZero q] [NeZero n]
local notation "R" => ZMod q
local notation "B" => ZMod n
variable {A : Type} [Fintype A]
variable (T : A → ZMod q) (F : A → ZMod q → ℝ)

theorem order {w L : ℕ} (hq : q = 2^w) (hL : 2*m+1 ≤ 2^L)
    {u : R} (hu : u * 2^L ≠ 0) : Wave m (chi u) := by
  refine ⟨CharacterShift.unit u,CharacterShift.add u,fun i hi hil ↦ ⟨1, fun he ↦ hu ?_⟩⟩
  have hd : addOrderOf u ∣ i := by
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    apply ZMod.injective_stdAddChar
    rw [AddChar.map_nsmul_eq_pow,AddChar.map_zero_eq_one]
    rwa [chi,mul_one] at he
  have hdq : addOrderOf u ∣ q := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  have hdq' : addOrderOf u ∣ 2^w := hdq.trans (dvd_of_eq hq)
  obtain ⟨b,_,hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdq'
  have hbl : b ≤ L := by
    have ht : 2^b ≤ 2^L := (le_of_eq hb.symm).trans ((Nat.le_of_dvd hi hd).trans (hil.trans hL))
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ht
  have hz : addOrderOf u ∣ 2^L := by rw [hb]; exact pow_dvd_pow 2 hbl
  rw [addOrderOf_dvd_iff_nsmul_eq_zero,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at hz
  rwa [mul_comm]

noncomputable def coeff (H : B → ℝ) (u : B) : ℂ := 𝔼 x, (H x:ℂ) * chi u x

theorem inversion (H : B → ℝ) (b : B) :
    (H b : ℂ) = ∑ u, coeff H u * chi u (-b) := by
  have h (u : B) : coeff H u * chi u (-b) =
      (∑ x, (H x:ℂ) * chi u (x-b)) / (Fintype.card B:ℂ) := by
    rw [coeff,expect_mul,Fintype.expect_eq_sum_div_card]
    simp only [mul_assoc,← CharacterShift.add,← sub_eq_add_neg]
  simp only [h,← sum_div]
  rw [sum_comm,sum_div]
  have he (x : B) :
      (∑ u, (H x:ℂ) * chi u (x-b)) / (Fintype.card B:ℂ) =
        if x = b then (H b:ℂ) else 0 := by
    rw [← Fintype.expect_eq_sum_div_card,← mul_expect,CharacterShift.orthogonal]
    split <;> simp_all only [mul_one,mul_zero]
  simp only [he]
  simp

theorem half_cycle {H : B → ℝ} {ε : ℝ} (hn : n = 2^(L+1)) (hm : 2*m+1 ≤ 2^L)
    (hε : 0 ≤ ε) (h : ∀ u, Wave m (chi u) → ‖coeff H u‖ ≤ ε) :
    |H (2^L) - H 0| ≤ (n:ℝ) * (2*ε) := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,inversion,inversion,
    ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have he : (n:ℝ)*(2*ε) = ∑ _ : B, 2*ε := by
    rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  rw [he]
  refine sum_le_sum fun u _ ↦ ?_
  by_cases hu : u * 2^L = 0
  · have hz : chi u (-(2^L)) = 1 := by
      rw [chi,mul_neg,hu,neg_zero,AddChar.map_zero_eq_one]
    rw [hz,neg_zero,CharacterShift.zero,sub_self,norm_zero]
    positivity
  have hc := h u (order hn hm hu)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,CharacterShift.unit,CharacterShift.unit,mul_one,two_mul]
  exact add_le_add hc hc

end

/-! ## Canceling the mask increment inside a periodic average -/

section
variable {q m n L w t d : ℕ} [NeZero q]
local notation "R" => ZMod q
local notation "B" => ZMod n
local notation "Point" => Cube m t
variable {A : Type} [Fintype A]
variable (T : A → ZMod q) (F : A → ZMod q → ℝ)

noncomputable def smooth (p : R) (G : R → ℝ) (x : R) := 𝔼 u, G (x+p*u)

theorem periodic (p : R) (G : R → ℝ) (x a : R) :
    smooth p G (x + p*a) = smooth p G x := by
  refine Fintype.expect_equiv (Equiv.addLeft a) _ _ fun u ↦ ?_
  simp only [Equiv.coe_addLeft,mul_add,add_assoc]

noncomputable def orbit (δ : R) (c : B) :=
  𝔼 a, smooth ((n:R)*δ) (F a) (T a + (c.val:R)*δ)

theorem lift (δ : R) (G : R → ℝ) (x : R) (r : ℕ) :
    smooth ((n:R)*δ) G (x + (((r:B).val):R)*δ) =
      smooth ((n:R)*δ) G (x + (r:R)*δ) := by
  have he : x + (r:R)*δ =
      x + (((r:B).val):R)*δ + ((n:R)*δ)*((r/n:ℕ):R) := by
    rw [ZMod.val_natCast]
    have ht : ((r%n:ℕ):R) + (n:R)*((r/n:ℕ):R) = (r:R) := by
      rw [← Nat.cast_mul,← Nat.cast_add,Nat.mod_add_div]
    conv_lhs => rw [← ht]
    ring
  rw [he,periodic]

theorem at_nat (δ : R) (r : ℕ) :
    orbit T F δ (r:B) = 𝔼 a, smooth ((n:R)*δ) (F a) (T a + (r:R)*δ) :=
  expect_congr rfl fun _ _ ↦ lift δ _ _ r

def index (z : B) (X : Point) : B := ∑ i, (X i).card • z

def back (δ : R) (z : B) : R := -((z.val:R)*δ)

theorem cancel [NeZero n] (δ : R) (G : R → ℝ) (x : R) (c z : B) (X : Point) :
    smooth ((n:R)*δ) G (x + (∑ i, (X i).card • back δ z) +
      ((c + index z X).val:R)*δ) = smooth ((n:R)*δ) G (x + (c.val:R)*δ) := by
  let a := ∑ i, (X i).card * z.val
  have hi : ((c.val + a : ℕ) : B) = c + index z X := by
    simp [a,index,nsmul_eq_mul,Nat.cast_sum]
  rw [← hi,lift]
  suffices h : (∑ i, (X i).card • back δ z) = -((a:R)*δ) by
    rw [h,Nat.cast_add]
    ring_nf
  simp only [back,a,Nat.cast_sum,Nat.cast_mul,sum_mul,smul_neg,sum_neg_distrib,
    nsmul_eq_mul,mul_assoc]

end

/-! ## One permutation of mask values per point -/

section
variable {q m n L w t d : ℕ} [NeZero q] [NeZero n]
local notation "R" => ZMod q
local notation "B" => ZMod n
local notation "Point" => Cube m t
variable {A : Type} [Fintype A]
variable (T : A → ZMod q) (F : A → ZMod q → ℝ)

variable (δ : ZMod q) (e : ZMod n → Cube m t → Equiv.Perm A)
  (hT : ∀ z X a, T (e z X a) = T a + ∑ i, (X i).card • back δ z)
  (hF : ∀ z a c, ∃ P : Cube m t → ZMod 2, Degree (bits m t) d P ∧
    ∀ X, F (e z X a) c = sign (P X))

include hT in
theorem permute (u z : B) (X : Point) :
    coeff (orbit T F δ) u = 𝔼 c : B, 𝔼 a, 𝔼 v : R,
      chi u c * ((∏ i, chi u z ^ (X i).card) *
      (F (e z X a) (T a + (c.val:R)*δ + (n:R)*δ*v) : ℂ)) := by
  refine (Fintype.expect_equiv (Equiv.addRight (index z X)) _
    (fun c ↦ (orbit T F δ c : ℂ) * chi u c) (fun c ↦ rfl)).symm.trans ?_
  refine expect_congr rfl fun c _ ↦ ?_
  simp only [Equiv.coe_addRight,orbit,Complex.ofReal_expect,expect_mul]
  refine (Fintype.expect_equiv (e z X) _ _ (fun a ↦ rfl)).symm.trans ?_
  refine expect_congr rfl fun a _ ↦ ?_
  rw [hT,cancel,CharacterShift.add,index,CharacterShift.weight]
  simp only [smooth,Complex.ofReal_expect,expect_mul]
  exact expect_congr rfl fun _ _ ↦ by ring

include hT hF in
theorem bound [Nonempty A] (hd : Fits d m) (u : B) (hu : Wave m (chi u)) :
    ‖coeff (orbit T F δ) u‖ ≤ factor ^ t := by
  obtain ⟨z,hz⟩ := MajorityPeak.uniform (t := t) hu hd
  rw [← expect_const (univ_nonempty : (univ : Finset (Point)).Nonempty)
    (coeff (orbit T F δ) u)]
  refine le_trans (le_of_eq (congrArg norm
    (expect_congr rfl fun X _ ↦ permute T F δ e hT u z X))) ?_
  rw [expect_comm]
  refine (PhasePacking.norm_average _).trans (expect_le univ_nonempty fun c _ ↦ ?_)
  rw [expect_comm]
  refine (PhasePacking.norm_average _).trans (expect_le univ_nonempty fun a _ ↦ ?_)
  rw [expect_comm]
  refine (PhasePacking.norm_average _).trans (expect_le univ_nonempty fun v _ ↦ ?_)
  obtain ⟨P,hp,hx⟩ := hF z a (T a + (c.val:R)*δ + (n:R)*δ*v)
  simp only [hx,← mul_expect,norm_mul,CharacterShift.unit,one_mul]
  exact hz P hp

end

/-! ## The difference between two consecutive averages -/

section
variable {q m n L w t d : ℕ} [NeZero q] [NeZero n]
local notation "R" => ZMod q
variable {A : Type} [Fintype A]
variable (T : A → ZMod q) (F : A → ZMod q → ℝ)

theorem parts (G : R → ℝ) (x p : R) :
    smooth (2*p) G x + smooth (2*p) G (x+p) = 2 * smooth p G x := by
  let H := fun u ↦ smooth (2*p) G u + smooth (2*p) G (u+p)
  have hp (u : R) : H (u+p) = H u := by
    unfold H
    rw [show u+p+p = u+2*p*1 by ring,periodic,add_comm]
  have hs (i : ℕ) : H (x+p*(i:R)) = H x := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.cast_succ,mul_add,mul_one,← add_assoc,hp,ih]
  have hu : smooth p H x = H x := by
    refine (expect_congr rfl ?_).trans (expect_const univ_nonempty _)
    intro v _
    simpa using hs v.val
  have he (a : R) : smooth p (smooth (2*p) G) (x+p*a) = smooth p G x := by
    rw [periodic,smooth]
    simp only [smooth]
    rw [expect_comm]
    refine (expect_congr rfl ?_).trans (expect_const univ_nonempty _)
    intro v _
    refine Fintype.expect_equiv (Equiv.addRight (2*v)) _ _ fun _ ↦ ?_
    rw [Equiv.coe_addRight]
    ring_nf
  change H x = _
  rw [← hu,two_mul]
  change (𝔼 v : R, (smooth (2*p) G (x+p*v) + smooth (2*p) G (x+p*v+p))) = _
  rw [expect_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · simpa only [smooth,mul_zero,add_zero] using he 0
  refine Eq.trans ?_ (he 1)
  refine expect_congr rfl fun v _ ↦ ?_
  rw [mul_one,add_right_comm]

noncomputable def row (j : ℕ) (z : R) :=
  𝔼 a, smooth (2^j) (F a) (T a + z)

theorem twice (j : ℕ) (z : R) :
    row T F (j+1) z + row T F (j+1) (z+2^j) = 2 * row T F j z := by
  rw [row,row,row,← expect_add_distrib,mul_expect]
  refine expect_congr rfl fun a _ ↦ ?_
  rw [pow_succ',← add_assoc,parts]

theorem step [Nonempty A] {j : ℕ} (z : R) (hl : L ≤ j) (hm : 2*m+1 ≤ 2^L)
    (e : ZMod (2^(L+1)) → Cube m t → Equiv.Perm A)
    (hT : ∀ v X a, T (e v X a) = T a + ∑ i, (X i).card • back ((2:ZMod q)^(j-L)) v)
    (hF : ∀ v a c, ∃ P : Cube m t → ZMod 2, Degree (bits m t) d P ∧
      ∀ X, F (e v X a) c = sign (P X)) (hd : Fits d m) :
    |row T F (j+1) z - row T F j z| ≤ (2:ℝ)^(L+1) * factor^t := by
  let T₀ := fun a ↦ T a + z
  let H := orbit T₀ F ((2:R)^(j-L)) (n := 2^(L+1))
  have ha : (2:R)^(L+1)*2^(j-L) = 2^(j+1) := by rw [← pow_add]; congr 1; omega
  have hb : (2:R)^L*2^(j-L) = 2^j := by rw [← pow_add]; congr 1; omega
  have h₀ : H 0 = row T F (j+1) z := by
    simpa only [H,T₀,row,Nat.cast_zero,Nat.cast_pow,Nat.cast_ofNat,zero_mul,add_zero,ha]
      using at_nat T₀ F (n := 2^(L+1)) ((2:R)^(j-L)) 0
  have h₁ : H (2^L) = row T F (j+1) (z+2^j) := by
    simpa only [H,T₀,row,Nat.cast_pow,Nat.cast_ofNat,ha,hb,add_assoc]
      using at_nat T₀ F (n := 2^(L+1)) ((2:R)^(j-L)) (2^L)
  have he : |H (2^L) - H 0| ≤ ((2^(L+1):ℕ):ℝ) * (2*factor^t) :=
    half_cycle rfl hm (by unfold factor; positivity) (bound T₀ F _ e
      (fun v X a ↦ by simp only [T₀,hT,add_right_comm (T a) _ z]) hF hd)
  rw [h₀,h₁,Nat.cast_pow,Nat.cast_ofNat,abs_le] at he
  have h₂ := twice T F j z
  rw [abs_le]
  constructor <;> linarith only [he.1,he.2,h₂]

end

/-! ## A response bound with a logarithmic digit window -/

section
variable {q m n L w t d : ℕ} [NeZero q] [NeZero n]
local notation "R" => ZMod q
variable {A : Type} [Fintype A]
variable (T : A → ZMod q) (F : A → ZMod q → ℝ)

def Supports (L m t d j : ℕ) : Prop :=
  ∃ e : ZMod (2^(L+1)) → Cube m t → Equiv.Perm A,
    (∀ v X a, T (e v X a) = T a + ∑ i, (X i).card • back ((2:R)^(j-L)) v) ∧
    ∀ v a c, ∃ P : Cube m t → ZMod 2, Degree (bits m t) d P ∧
      ∀ X, F (e v X a) c = sign (P X)

theorem end_row (hq : q = 2^w) (z : R) :
    row T F w z = 𝔼 a, F a (T a + z) := by
  have hz : (2:R)^w = 0 := by
    rw [show (2:R) = ↑(2:ℕ) by simp,← Nat.cast_pow,← hq,ZMod.natCast_self]
  simp only [row,smooth,hz,zero_mul,add_zero,expect_const univ_nonempty]

theorem chain [Nonempty A] {l : ℕ} (hq : q = 2^w) (hl : L ≤ l) (hw : l ≤ w)
    (hm : 2*m+1 ≤ 2^L) (hd : Fits d m) (z : R)
    (he : ∀ j ∈ Ico l w, Supports T F L m t d j) :
    |(𝔼 a, F a (T a+z)) - row T F l z| ≤ (w:ℝ) * (2^(L+1) * factor ^ t) := by
  rw [← end_row T F hq,← sum_Ico_sub (fun j ↦ row T F j z) hw]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Ico l w, (2:ℝ)^(L+1) * factor^t := by
      refine sum_le_sum fun j hj ↦ ?_
      obtain ⟨e,hT,hF⟩ := he j hj
      exact step T F z (hl.trans (mem_Ico.mp hj).1) hm e hT hF hd
    _ ≤ _ := by
      rw [sum_const,Nat.card_Ico,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _))
        (by unfold factor; positivity)

theorem shift [Nonempty A] {l : ℕ} (hq : q = 2^w) (hl : L ≤ l) (hw : l ≤ w)
    (hm : 2*m+1 ≤ 2^L) (hd : Fits d m)
    (he : ∀ j ∈ Ico l w, Supports T F L m t d j) (v z : R) :
    |(𝔼 a, F a (T a + (z+2^l*v))) - 𝔼 a, F a (T a + z)| ≤
      2 * ((w:ℝ) * (2^(L+1) * factor ^ t)) := by
  have hp : row T F l (z+2^l*v) = row T F l z := by
    refine expect_congr rfl fun a _ ↦ ?_
    rw [← add_assoc,periodic]
  have h₁ := chain T F hq hl hw hm hd (z+2^l*v) he
  have h₀ := chain T F hq hl hw hm hd z he
  rw [hp] at h₁
  rw [two_mul]
  exact (abs_sub_le _ (row T F l z) _).trans (add_le_add h₁ ((abs_sub_comm _ _).le.trans h₀))

end

end FormalProof4FHE.LWE.GSWOneCircular.DigitWindow
