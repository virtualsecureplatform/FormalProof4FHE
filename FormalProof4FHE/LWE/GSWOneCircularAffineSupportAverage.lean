import FormalProof4FHE.LWE.GSWOneCircularAffineSupportSize

/-! # The mean fit probability and a level in the original family -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.AffineSupport
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)
open NativeXor (Fits val)
open NativeShort (price ratio)

/-! ## Mean coverage of a randomized affine description -/

section

variable {n q m W B : ℕ}
local notation "Key" => Bits n
local notation "Bag" => Finset (Bits n)

variable {L I : Type} [Fintype L] [Fintype I] [Nonempty L]
variable {D : ℕ}

noncomputable def rate (X : I → Key) (S : Bag) :=
  𝔼 i, if X i ∈ S then (1:ℝ) else 0

noncomputable def probability (X : I → Key) (s : Key) :=
  𝔼 i, if X i = s then (1:ℝ) else 0

theorem rate_nn (X : I → Key) (S : Bag) : 0 ≤ rate X S :=
  Finset.expect_nonneg fun i _ ↦ by split <;> norm_num

theorem rate_sq (X : I → Key) (S : Bag) :
    rate X S ^ 2 ≤ (S.card:ℝ) * ∑ s ∈ S, probability X s ^ 2 := by
  have he : rate X S = ∑ s ∈ S, probability X s := by
    simp only [probability,← Finset.expect_sum_comm,Finset.sum_ite_eq,rate]
  rw [he]
  simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1:ℝ)) (probability X)

theorem collision (X : I → Key) (S : Bag) (D : ℕ) :
    (∑ s ∈ S, probability X s ^ 2) * ratio n 0^D ≤ price X D := by
  simp only [probability,sq,Fintype.expect_mul_expect,← Finset.expect_sum_comm,NativeShort.price]
  rw [Finset.expect_mul]
  refine Finset.expect_le_expect fun i _ ↦ ?_
  rw [Finset.expect_mul]
  refine Finset.expect_le_expect fun j _ ↦ ?_
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq]
  by_cases h : X j = X i
  · simp only [h,ite_true,NativeShort.dist,NativeShort.dif,ne_eq,not_true_eq_false,
      Finset.filter_false,Finset.card_empty]
    split
    · exact le_rfl
    unfold NativeShort.ratio
    positivity
  simp only [ite_eq_right h,ite_self]
  unfold NativeShort.ratio
  positivity

theorem bound (X : I → Key) (D : ℕ) {S : Bag}
    (h : Separate q W B (limit n)) (hm : Models q W B S) :
    rate X S ^ 2 * ratio n 0^D ≤ (limit n:ℝ) * price X D := by
  have hp : 0 ≤ ratio n 0^D := by unfold NativeShort.ratio; positivity
  refine (mul_le_mul_of_nonneg_right (rate_sq X S) hp).trans ?_
  rw [mul_assoc]
  exact mul_le_mul (by exact_mod_cast (support h hm).le) (collision X S D)
    (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hp) (Nat.cast_nonneg _)

theorem average (X : L → I → Key) (S : L → Bag) (D : ℕ)
    (h : Separate q W B (limit n)) (hm : ∀ l, Models q W B (S l)) :
    (𝔼 l, rate (X l) (S l))^2 * ratio n 0^D ≤ (limit n:ℝ) * 𝔼 l, price (X l) D := by
  have hp : 0 ≤ ratio n 0^D := by unfold NativeShort.ratio; positivity
  refine (mul_le_mul_of_nonneg_right (HelperEntropy.square_mean Finset.univ_nonempty _) hp).trans ?_
  rw [Finset.expect_mul,Finset.mul_expect]
  exact Finset.expect_le_expect fun l _ ↦ bound (X l) D h (hm l)

end

/-! ## A native level with logarithmically many higher digits -/

section

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

variable (k : ℕ)
local notation "M" => limit (dimension k)
local notation "R" => wideRadius k

noncomputable def cap : Polynomial ℕ := 4*(size+1)^2

theorem cap_le : M ≤ cap.eval k := by
  rw [cap,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_one,
    Polynomial.eval_ofNat,size_eq]
  exact limit_le _

def digits (k : ℕ) := Nat.log 2 (limit (dimension k)) + 1

def level (k : ℕ) := width k - digits k

theorem more : M < 2^digits k := Nat.lt_pow_succ_log_self (by decide) _

theorem cover : 2^digits k ≤ 2*M := by
  rw [digits,pow_succ']
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ (limit_pos _).ne')

theorem growth : ∀ᶠ i in atTop, 2*limit (dimension i)*2^digits i < 2^scale i := by
  filter_upwards [eventually_polynomial_lt (4*cap^2)] with i hi
  rw [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow] at hi
  have he := Nat.mul_le_mul_left (2*limit (dimension i)) (cover i)
  refine he.trans_lt (lt_of_le_of_lt ?_ (hi.trans_le (Nat.pow_le_pow_right (by decide)
    (show i ≤ scale i from Nat.le_succ _))))
  rw [show ∀ z : ℕ, 2*z*(2*z) = 4*z^2 from fun z ↦ by ring]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (cap_le i) 2)

theorem within (h : 2*M*2^digits k < 2^scale k) : digits k < scale k := by
  by_contra! hh
  exact (not_le_of_gt h) ((Nat.pow_le_pow_right (by decide) hh).trans
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (limit_pos _))))

theorem level_range (h : digits k < scale k) : cutoff k ≤ level k ∧ level k < width k := by
  have hp : 0 < digits k := Nat.succ_pos _
  have hw : scale k ≤ width k := by unfold width scale; nlinarith
  unfold cutoff level width at *
  omega

theorem separate (hk : 1 ≤ k) (h : 2*M*2^digits k < 2^scale k) :
    Separate (modulus k) (2^level k) R M := by
  have hh := within k h
  have hw : scale k ≤ width k := by unfold width scale; nlinarith
  have he : 2^digits k * 2^level k = modulus k := by
    rw [← pow_add,level,Nat.add_sub_of_le (hh.le.trans hw)]
    unfold modulus
    rfl
  constructor
  · apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^digits k))
    rw [he,← radius_eq k hk,mul_left_comm,← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right h (by unfold wideRadius weight radius; positivity)
  exact (Nat.mul_le_mul_right _ (show M+1 ≤ 2^digits k from more k)).trans_eq he

end

end FormalProof4FHE.LWE.GSWOneCircular.AffineSupport
