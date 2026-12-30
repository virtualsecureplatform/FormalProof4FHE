import FormalProof4FHE.LWE.GSWOneCircularUniformMomentSecurity
import FormalProof4FHE.LWE.GSWOneCircularLevelUniformSecurity
import FormalProof4FHE.LWE.GSWOneCircularCharacterShiftComparison

/-! # First harmonic estimates after rounding to a short public query -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.QueryCharacter
open Filter Finset
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open FreeSet (aux rounds)
open HelperEntropy (high)
open CharacterShift (chi)
open PrecisionBudget (span)

/-! ## Bounded centered smooth weights from cyclic characters -/

section
variable {d q u v : ℕ} [NeZero q] [NeZero u] [NeZero v]
local notation "R" => ZMod q
local notation "V" => ZMod v
local notation "mag" => LatticeCrypto.centeredRepr
local notation "ψ" => ZMod.stdAddChar

theorem real_mean {I : Type} [Fintype I] (f : I → ℂ) :
    (𝔼 i, f i).re = 𝔼 i, (f i).re := by
  simp only [Fintype.expect_eq_sum_div_card,Complex.div_natCast_re,Complex.re_sum]

theorem norm_mean {I : Type} [Fintype I] [Nonempty I] (f : I → ℂ)
    (hf : ∀ i, ‖f i‖ = 1) : ‖𝔼 i, f i‖ ≤ 1 := by
  rw [Fintype.expect_eq_sum_div_card,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  exact (norm_sum_le _ _).trans (by simp [hf])

theorem unit (x : R) : ‖ψ x‖ = 1 := by rw [ZMod.stdAddChar_apply,Circle.norm_coe]

theorem exponential (a : ℤ) :
    ψ (a:R) = Complex.exp (↑(2*Real.pi*a/q:ℝ)*Complex.I) := by
  rw [ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring

omit [NeZero u] in
theorem lift (hq : q = u*v) (x : V) : ψ (high hq x) = ψ x := by
  have hu : 0 < u := Nat.pos_of_ne_zero fun hu ↦
    (NeZero.ne q) (hq.trans (by rw [hu,zero_mul]))
  change ψ (↑(u*x.val):R) = ψ x
  rw [ZMod.stdAddChar_apply,ZMod.toCircle_natCast,ZMod.stdAddChar_apply,ZMod.toCircle_apply x]
  congr 1
  rw [hq]
  push_cast
  field_simp
  exact mul_div_mul_left _ _ (by exact_mod_cast hu.ne')

omit [NeZero q] in
theorem angle (a : ℤ) : |2*Real.pi*a/q| ≤ 8*↑a.natAbs/(q:ℝ) := by
  rw [abs_div,show |(q:ℝ)| = (q:ℝ) by simp,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi),
    ← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  gcongr
  linarith only [Real.pi_le_four]

noncomputable def test (b : ℂ) (x : R) := (b * ψ x).re

theorem centered (hq : 1 < q) {b : ℂ} (hb : ‖b‖ ≤ 1) :
    LevelUniform.Centered (test (q := q) b) := by
  let : Fact (1 < q) := ⟨hq⟩
  constructor
  · have he := CharacterShift.orthogonal (1:R) 0
    simp only [chi,sub_zero,mul_one,ite_eq_right one_ne_zero] at he
    unfold test
    rw [← real_mean,← mul_expect,he,mul_zero,Complex.zero_re]
  intro x
  refine (Complex.abs_re_le_norm _).trans ?_
  rwa [norm_mul,unit,mul_one]

theorem smooth {b : ℂ} (hb : ‖b‖ ≤ 1) (x e : R)
    (he : 8*(mag e).natAbs ≤ q) :
    |test b (e+x) - test b x| ≤ 16*↑(mag e).natAbs/(q:ℝ) := by
  have hx : ‖ψ e - 1‖ ≤ 16*↑(mag e).natAbs/(q:ℝ) := by
    have hn : ‖(↑(2*Real.pi*(mag e)/q:ℝ):ℂ) * Complex.I‖ ≤
        8*↑(mag e).natAbs/(q:ℝ) := by
      rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact angle _
    have hh := hn.trans (div_le_one_of_le₀ (by exact_mod_cast he) (by positivity))
    conv_lhs => rw [LatticeCrypto.centeredRepr_intCast e,exponential]
    refine (Complex.norm_exp_sub_one_le hh).trans ?_
    exact (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 2)).trans (by ring_nf; exact le_rfl)
  unfold test
  rw [← Complex.sub_re,AddChar.map_add_eq_mul,← mul_sub,← sub_one_mul]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_mul,unit,mul_one]
  exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans hx

end

/-! ## A lower bound on the harmonic retained by independent discarded digits -/

section
variable {d q u v : ℕ} [NeZero q] [NeZero u] [NeZero v]
local notation "R" => ZMod q
local notation "U" => ZMod u
local notation "ψ" => ZMod.stdAddChar

noncomputable def digit (q u : ℕ) [NeZero q] [NeZero u] (b : Bool) :=
  𝔼 x : ZMod u, ψ (if b then -(x.val:ZMod q) else (x.val:ZMod q))

noncomputable def factor (q u d : ℕ) [NeZero q] [NeZero u] :=
  digit q u false * digit q u true ^ d

theorem norm_digit (b : Bool) : ‖digit q u b‖ ≤ 1 :=
  norm_mean _ fun _ ↦ unit _

theorem norm_factor : ‖factor q u d‖ ≤ 1 := by
  rw [factor,norm_mul,norm_pow]
  exact (mul_le_of_le_one_left (by positivity) (norm_digit _)).trans
    (pow_le_one₀ (norm_nonneg _) (norm_digit _))

omit [NeZero u] in
theorem short (hq : q = u*v) {a : ℤ} (ha : a.natAbs ≤ u) :
    1-32/(v:ℝ)^2 ≤ (ψ (a:R)).re := by
  rw [exponential,Complex.exp_ofReal_mul_I_re]
  have hu : 0 < u := Nat.pos_of_ne_zero fun hu ↦
    (NeZero.ne q) (hq.trans (by rw [hu,zero_mul]))
  have hv := NeZero.pos v
  have he : |2*Real.pi*a/q| ≤ (8:ℝ)/v := by
    refine (angle a).trans ?_
    rw [hq,Nat.cast_mul,div_le_div_iff₀ (by positivity) (by positivity)]
    rw [← mul_assoc]
    gcongr
  have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,div_pow (8:ℝ)] at hh
  refine le_trans ?_ Real.one_sub_sq_div_two_le_cos
  rw [show (32:ℝ)/v^2 = (8^2/v^2)/2 by ring]
  gcongr

theorem lower_digit (hq : q = u*v) (b : Bool) : 1-32/(v:ℝ)^2 ≤ ‖digit q u b‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [digit,real_mean]
  conv_lhs => rw [← expect_const (ι := U) univ_nonempty (1-32/(v:ℝ)^2)]
  refine expect_le_expect fun x _ ↦ ?_
  cases b
  · simpa only [Int.cast_natCast,Bool.false_eq_true,↓reduceIte] using
      short hq (a := (x.val:ℤ)) (by have := x.val_lt; omega)
  simpa only [Int.cast_neg,Int.cast_natCast,↓reduceIte] using
    short hq (a := -(x.val:ℤ)) (by have := x.val_lt; omega)

theorem retains (hq : q = u*v) {l t : ℕ} (ht : 1 ≤ t) (hv : 64*t ≤ v^2)
    (hd : 2*(d+1) ≤ t*l) : (1/2:ℝ)^l ≤ ‖factor q u d‖^2 := by
  have hv₀ := NeZero.pos v
  let x : ℝ := 1-32/(v:ℝ)^2
  have hh : (64:ℝ)*t ≤ (v:ℝ)^2 := by exact_mod_cast hv
  have h₀ : 0 ≤ x := by
    unfold x
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    linarith only [hh,show 1 ≤ (t:ℝ) by exact_mod_cast ht]
  have h₁ : x ≤ 1 := sub_le_self _ (by positivity)
  have hl : 1/2 ≤ x^t := by
    refine le_trans ?_ (one_add_mul_sub_le_pow (by linarith only [h₀] : -1 ≤ x) t)
    unfold x
    field_simp
    linarith only [hh]
  have hp : x^(d+1) ≤ ‖factor q u d‖ := by
    rw [pow_succ',factor,norm_mul,norm_pow]
    exact mul_le_mul (lower_digit hq false)
      (pow_le_pow_left₀ h₀ (lower_digit hq true) d) (by positivity) (norm_nonneg _)
  refine (pow_le_pow_left₀ (by norm_num) hl l).trans ?_
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hp 2)
  rw [← pow_mul,← pow_mul,mul_comm (d+1)]
  exact pow_le_pow_of_le_one h₀ h₁ hd

end

/-! ## Bounds at a power of two proportional to log log k -/

section

variable (k : ℕ)
local notation "d" => aux k
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "E" => WideCenter.radius k
local notation "mag" => LatticeCrypto.centeredRepr

variable {v : ℕ} [NeZero v]

variable {l : ℕ}

variable {u : ℕ} [NeZero u]

variable {m : ℕ}
local notation "L" => span k
local notation "r₀" => rounds k

def bits := min (Nat.log 2 r₀ + 7) w
def quantum := 2^(w-bits k)
def small := 2^(bits k)
instance : NeZero (small k) := ⟨by unfold small; positivity⟩
instance : NeZero (quantum k) := ⟨by unfold quantum; positivity⟩

theorem joins : w = w-bits k+bits k :=
  (Nat.sub_add_cancel (min_le_right _ w)).symm

theorem split : p = quantum k * small k := by
  rw [small,quantum,← pow_add,← joins]
  unfold modulus
  rfl

theorem bounds (hr : 16 ≤ r₀) : 64*r₀ ≤ small k ∧ small k ≤ 128*r₀ := by
  have hw : 65536*r₀ ≤ w :=
    (Nat.mul_le_mul_right _ (GateGrowth.span_large k hr).1).trans (FreeSet.below k)
  have hl : Nat.log 2 r₀ ≤ r₀ := Nat.log_le_self _ _
  have he : bits k = Nat.log 2 r₀ + 7 := min_eq_left (by omega)
  have hx := Nat.lt_pow_succ_log_self (by decide : 1 < 2) r₀
  have hy := Nat.pow_log_le_self 2 (by omega : r₀ ≠ 0)
  rw [small,he,pow_add]
  rw [pow_succ] at hx
  omega

theorem mass (hr : 16 ≤ r₀) : 2*(d+1) ≤ 20*r₀^2*L := by
  have hd : d ≤ 8*L*r₀^2 := by
    change 2*r₀*w ≤ _
    have := Nat.mul_le_mul_left (2*r₀) (FreeSet.above k (by omega))
    linarith only [this]
  have hl := (GateGrowth.span_large k hr).1
  have : 0 < r₀ := by omega
  have hm : 1 ≤ L*r₀^2 := Nat.mul_pos (by omega) (by positivity)
  linarith only [hm,hd]

noncomputable def gain := factor p (quantum k) d

theorem large (hr : 16 ≤ r₀) : (1:ℝ)/(k+1) ≤ ‖gain k‖^2 := by
  have hv : 64*(20*r₀^2) ≤ (small k)^2 := by
    have hh := Nat.pow_le_pow_left (bounds k hr).1 2
    nlinarith only [hh,sq_nonneg r₀]
  have : 0 < r₀ := by omega
  have ht : 1 ≤ 20*r₀^2 := by exact Nat.succ_le_of_lt (by positivity)
  refine le_trans ?_ (retains (split k) ht hv (mass k hr))
  rw [_root_.one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) (by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero k))

theorem size (hr : 16 ≤ r₀) : 16*E^2 ≤ p := by
  have hw : 65536*r₀ ≤ w :=
    (Nat.mul_le_mul_right _ (GateGrowth.span_large k hr).1).trans (FreeSet.below k)
  change 16*(2^(w/3/3))^2 ≤ _
  rw [show (16:ℕ) = 2^4 by decide,← pow_mul,← pow_add,show p = 2^w by unfold modulus; rfl]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem weights (hr : 16 ≤ r₀) {b : ℂ} (hb : ‖b‖ ≤ 1) :
    LevelUniform.Centered (test (q := p) b) ∧ LevelUniform.Smooth k (test b) := by
  have he : 0 < E := by unfold WideCenter.radius; positivity
  have hp := size k hr
  have hw : 16*E ≤ p := (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)).trans hp
  refine ⟨centered (by omega) hb,?_⟩
  intro e hx
  refine le_trans (expect_le_expect fun x _ ↦ smooth hb x e (by omega)) ?_
  rw [expect_const univ_nonempty,_root_.one_div_pow]
  have ht : ((E:ℕ):ℝ) = 2^(WideCenter.depth k) := by
    unfold WideCenter.radius WideCenter.depth
    push_cast
    rfl
  have hp₀ := NeZero.pos p
  rw [← ht,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh : 16*(mag e).natAbs * E ≤ p := by
    rw [mul_assoc]
    exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hx)) (by rwa [← sq])
  rw [one_mul]
  exact_mod_cast hh

end

end FormalProof4FHE.LWE.GSWOneCircular.QueryCharacter
