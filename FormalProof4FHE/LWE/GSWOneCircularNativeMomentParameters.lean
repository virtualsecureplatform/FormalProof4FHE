import FormalProof4FHE.LWE.GSWOneCircularNativeMomentLeaves

/-! # A vanishing fraction of unread bits at the native parameters -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeMoment
open Prediction
open NativeCube (Balanced)
open LeftoverHash (binarySubsetSum)

section

variable {n u a g k m : ℕ}

theorem choose_bound (h : 6*n ≤ 2^a*u) :
    (n.choose u : ℝ) ≤ ((2:ℝ)^a / 2)^u := by
  have he := Real.pow_div_factorial_le_exp _ (by positivity : (0:ℝ) ≤ u) u
  have hx : Real.exp (u:ℝ) ≤ 3^u := by
    rw [← mul_one (u:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have hn : (n:ℝ) ≤ (2:ℝ)^a / 6 * u := by
    have hh : 6*(n:ℝ) ≤ (2:ℝ)^a*u := by exact_mod_cast h
    linarith
  refine (Nat.choose_le_pow_div u n).trans ?_
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn u)
    (by positivity : (0:ℝ) ≤ u.factorial)).trans ?_
  rw [mul_pow,mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (he.trans hx) (by positivity :
    (0:ℝ) ≤ ((2:ℝ)^a/6)^u)).trans ?_
  rw [← mul_pow,show (2:ℝ)^a/6 * 3 = 2^a / 2 by ring]

theorem small (h : 6*n ≤ 2^a*u) (hb : m*(2*g+k) ≤ u) :
    ((2:ℝ)^g)^m * ((n.choose u : ℝ) * (((2:ℝ)^g)^(m-1) * (1/(2:ℝ)^a)^u)) ≤
      ((1/2:ℝ)^k)^m := by
  calc
    _ = (((2:ℝ)^g)^m * ((2:ℝ)^g)^(m-1)) * ((n.choose u : ℝ) * (1/(2:ℝ)^a)^u) :=
      by ring
    _ ≤ (((2:ℝ)^g)^m * ((2:ℝ)^g)^m) * (((2:ℝ)^a/2)^u * (1/(2:ℝ)^a)^u) := by
      have hc := choose_bound h
      have hu : (1:ℝ) ≤ 2^g := one_le_pow₀ (by norm_num)
      gcongr
      omega
    _ = (2:ℝ)^(g*m+g*m) / 2^u := by
      rw [← mul_pow ((2:ℝ)^a/2),show (2:ℝ)^a/2*(1/2^a) = 1/2 by field_simp,
        ← pow_mul,← pow_add,div_pow,one_pow,mul_one_div]
    _ ≤ _ := by
      rw [← pow_mul,div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
        ← pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      convert hb using 1
      ring

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem error_bound (ha : 0 < a) (hG : Covers (2*a) G) (hg : Fintype.card G = 2^g)
    (hc : 6*n ≤ 2^a*u) (hb : 2^(2*a)*(2*g+k) ≤ u)
    (D : G → G) (hD : NativeCube.Representative (2*a) D)
    (J : (Fin n → G) → G → Bits n → ℝ) (h : ∀ T z, Readable u (J T z)) :
    (𝔼 s, |NativeBias.correlated D J s - NativeBias.independentMean J s|) ≤ (1/2:ℝ)^k := by
  apply le_of_pow_le_pow_left₀ (by positivity : 2^(2*a) ≠ (0:ℕ)) (by positivity)
  refine (compare a ha hG D hD J h).trans ?_
  rw [hg,Nat.cast_pow,Nat.cast_ofNat]
  exact small hc hb

end

/-! ## A vanishing fraction of unread bits at the native parameters -/

section

open OracleComp Filter
open scoped FormalProof4FHE ENNReal
open GSWSampling Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot square_bound)
open NativeCube (Enough)
open NativeHybrid (Accurate)
variable (k : ℕ)
local notation "N" => dimension k
local notation "J" => atRoot k
local notation "g" => NativeAux.bits k
local notation "im" => HelperEntropy.Image k
local notation "Scores" => HelperEntropy.Observation k → Bits (dimension k) → ℝ

/-- A finite tradeoff between the number of free bits and the moment order. -/
def Valid (a u : ℕ) :=
  0 < a ∧ Enough k (2*a) ∧ 6*N ≤ 2^a * u ∧ 2^(2*a)*(2*g+k) ≤ u

theorem image_covers (r : ℕ) : Covers r (im) := by
  apply of_exponent (width J)
  intro x
  funext i
  rw [Pi.smul_apply,Pi.zero_apply,← show modulus J = 2^width J by unfold modulus; rfl]
  rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]

theorem accurate {a u : ℕ} (hv : Valid k a u)
    (F : Scores) (hf : ∀ X, Readable u (F X)) :
    Accurate k (2*a) F ((1/2:ℝ)^k) := by
  intro Y
  exact error_bound hv.1 (image_covers k _) (NativeAux.image_card k)
    hv.2.2.1 hv.2.2.2 _ (NativeCube.representative k (2*a))
    (fun T z ↦ F (Y T z)) (fun _ _ ↦ hf _)

def order (i : ℕ) := max 1 (Nat.log 2 (atRoot i) - 3)

def reserve (i : ℕ) :=
  max (6*dimension i / 2^(order i) + 1)
    (2^(2*order i) * (2*NativeAux.bits i+i))

local notation "a" => order k
local notation "U" => reserve k

theorem order_upper : 2^a ≤ J := by
  have hj : 2 ≤ J := by unfold atRoot; omega
  apply le_trans _ (Nat.pow_log_le_self 2 (show J ≠ 0 by omega))
  exact Nat.pow_le_pow_right (by decide) (max_le
    (Nat.le_log_of_pow_le (by decide : 1 < 2) hj) (Nat.sub_le _ _))

theorem order_lower : J < 16 * 2^a := by
  have hx := Nat.lt_pow_succ_log_self Nat.one_lt_two J
  rw [show (16:ℕ) = 2^4 by decide,← pow_add]
  exact hx.trans_le (Nat.pow_le_pow_right (by decide) (by unfold order; omega))

theorem power_bound : 2^(2*a) ≤ J^2 := by
  rw [mul_comm 2 a,pow_mul]
  exact Nat.pow_le_pow_left (order_upper k) _

theorem valid : Valid k a U := by
  refine ⟨lt_of_lt_of_le (by decide : 0 < (1:ℕ)) (le_max_left _ _),?_,?_,le_max_right _ _⟩
  · exact (Nat.add_le_add_right (power_bound k) 1).trans
      ((by rw [add_sq]; omega : J^2+1 ≤ (J+1)^2).trans
        (Nat.pow_le_pow_right (by omega : 1 ≤ J+1) (by decide : 2 ≤ 4)))
  · exact (Nat.lt_mul_div_succ (6*N) (by positivity : 0 < 2^a)).le.trans
      (Nat.mul_le_mul_left _ (le_max_left _ _))

def constantFactor : ℕ := 36*(4*36^3 + 1)

theorem width_bound : 2*g+k ≤ (4*36^3+1)*(k+1)^3*(J+1) := by
  have he : g = 2*(J+1)^7 := by
    unfold NativeAux.bits
    rw [dim_formula]
    unfold width scale
    ring
  have hh : k ≤ (k+1)^3*(J+1) :=
    (Nat.le_succ _).trans ((Nat.le_self_pow (by decide : 3 ≠ 0) _).trans
      (Nat.le_mul_of_pos_right _ (by omega)))
  calc
    _ = 4*((J+1)^2)^3*(J+1)+k := by rw [he]; ring
    _ ≤ 4*(36*(k+1))^3*(J+1) + (k+1)^3*(J+1) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (HelperEntropy.root_upper k) _))) hh
    _ = _ := by ring

theorem reserved_upper :
    U ≤ constantFactor*(k+1)^4*(J+1) := by
  have hw : 2^(2*a) ≤ 36*(k+1) :=
    (power_bound k).trans ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      (HelperEntropy.root_upper k))
  have hj : k+1 < 16 * 2^a * (J+1) := by
    have hl := square_bound k
    have ht := Nat.mul_lt_mul_of_pos_right (order_lower k) (by omega : 0 < J+1)
    nlinarith
  apply max_le
  · apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^a)).mpr
    rw [dim_formula]
    calc
      _ = 12*(k+1)^4*(k+1) := by ring
      _ < 12*(k+1)^4*(16*2^a*(J+1)) := Nat.mul_lt_mul_of_pos_left hj (by positivity)
      _ = 192*(k+1)^4*(J+1)*2^a := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (by decide : 192 ≤ constantFactor)))
  · refine (Nat.mul_le_mul hw (width_bound k)).trans_eq ?_
    unfold constantFactor
    ring

theorem vanishing (c : ℕ) :
    ∀ᶠ i in atTop, c * reserve i ≤ dimension i := by
  filter_upwards [BooleanRestriction.depth_space 0 (c*constantFactor*2)] with i hi
  rw [BooleanRestriction.depthBound,pow_one] at hi
  have hj : 1 ≤ atRoot i := by unfold atRoot; omega
  have hu : c*constantFactor*(atRoot i+1) ≤ i+1 := by
    refine le_trans (Nat.mul_le_mul_left _ (show atRoot i+1 ≤ 2*atRoot i by omega)) ?_
    rw [← mul_assoc]
    exact hi
  rw [dim_formula]
  calc
    _ ≤ c * (constantFactor*(i+1)^4*(atRoot i+1)) := Nat.mul_le_mul_left _ (reserved_upper i)
    _ = c*constantFactor*(atRoot i+1)*(i+1)^4 := by ring
    _ ≤ (i+1)*(i+1)^4 := Nat.mul_le_mul_right _ hu
    _ = (i+1)^5 := by ring
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeMoment
