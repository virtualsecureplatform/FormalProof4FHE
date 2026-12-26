import FormalProof4FHE.LWE.GSWOneCircularWordSwapInstall

/-! # A polynomial test bound that charges only the digits above the offset -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WordSwap
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativeWord (column vector bottom bottom_rep Accurate)
open NativeParity (accept)
open NativeCube (Dual Room Representative Tree tree_dual)
open NativeBias (correlated independentMean)
open NativePublic (run bump front)
open HelperEntropy (exchange)

/-! ## Using the density of the low digits in the polynomial comparison -/

section

variable {n r : ℕ}
variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Rows" => Fin n → G
local notation "K" => (Fintype.card G : ℝ)
local notation "JType" => (Fin n → G) → G → Bits n → ℝ
open NativeBias (deviation integrate sampleAt)
open NativeCube (deviation_balanced loss)

/-- Charge the maximum density of the added digits, relative to uniform,
instead of the size of the group. -/
theorem scaled_bound (D : G → G) (hD : Representative (r+1) D)
    (a c : ℝ) (he : c*a = K) (hc : 0 ≤ c) (ha : ∀ z, |a * deviation D z| ≤ 1)
    (W : Bits n → ℝ) (hw : ∀ s, |W s| ≤ 1)
    (J : JType) {B : ℝ} (h : ∀ T z, Dual r B (J T z)) :
    ((𝔼 T, 𝔼 s, 𝔼 d, W s * J T (binarySubsetSum T s + D d) s) -
      𝔼 T, 𝔼 s, 𝔼 z, W s * J T z s)^(2^(r+1)) ≤
        loss n (r+1) * (c * B)^(2^(r+1)) := by
  let f := fun z ↦ a * deviation D z
  have hf : NativeCube.Balanced (r+1) f := by
    intro y
    simp only [f,← Finset.mul_expect,deviation_balanced D hD y,mul_zero]
  have hi (T : Rows) :
      c * (𝔼 z, 𝔼 s, sampleAt f T z s * W s * J T z s) =
      (𝔼 s, 𝔼 d, W s * J T (binarySubsetSum T s + D d) s) - 𝔼 s, 𝔼 z, W s * J T z s := by
    rw [Finset.expect_comm,Finset.mul_expect,← Finset.expect_sub_distrib]
    refine Finset.expect_congr rfl fun s _ ↦ ?_
    conv_lhs => simp only [sampleAt,f,mul_assoc,← Finset.mul_expect,← mul_assoc c a,he]
    exact integrate D _ (fun z ↦ W s * J T z s)
  rw [← Finset.expect_sub_distrib]
  simp_rw [← hi,← Finset.mul_expect]
  rw [mul_pow,mul_pow]
  have hm := NativeCube.adaptive (NativeCube.pullsBack_id G n) _ hf ha W hw J h
  exact (mul_le_mul_of_nonneg_left hm (pow_nonneg hc _)).trans_eq (by ring)

theorem scaled_absolute (D : G → G) (hD : Representative (r+1) D)
    (a c : ℝ) (he : c*a = K) (hc : 0 ≤ c) (ha : ∀ z, |a * deviation D z| ≤ 1)
    (J : JType) {B : ℝ} (h : ∀ T z, Dual r B (J T z)) :
    (𝔼 s, |correlated D J s - independentMean J s|)^(2^(r+1)) ≤
      loss n (r+1) * (c * B)^(2^(r+1)) := by
  let W := fun s ↦ if correlated D J s - independentMean J s < 0 then (-1:ℝ) else 1
  have hw (s) : |W s| ≤ 1 := by unfold W; split <;> norm_num
  refine le_trans ?_ (scaled_bound D hD a c he hc ha W hw J h)
  rw [Finset.expect_comm,Finset.expect_comm
    (f := fun T s ↦ 𝔼 z, W s * J T z s),← Finset.expect_sub_distrib]
  refine le_of_eq ?_
  congr 1
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  simp only [← Finset.mul_expect,← mul_sub]
  change |correlated D J s - independentMean J s| =
    W s * (correlated D J s - independentMean J s)
  unfold W
  split
  next ht => rw [abs_of_neg ht,neg_one_mul]
  next ht => rw [abs_of_nonneg (le_of_not_gt ht),one_mul]

end

/-! ## The width charged for a response after adding uniform low digits -/

section

variable {q g h r u b k : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "JType" => (Fin u → ZMod q) → ZMod q → Bits u → ℝ

open NativeBias (deviation)

theorem fiber (hq : q = 2^g * 2^h) (z : Q) :
    (Finset.univ.filter fun x : Q ↦ z = bottom h x).card ≤ 2^g := by
  let S := Finset.univ.filter fun x : Q ↦ z = bottom h x
  let p : S → Fin (2^g) := fun x ↦ ⟨x.val.val / 2^h,
    (Nat.div_lt_iff_lt_mul (by positivity)).mpr (hq ▸ x.val.val_lt)⟩
  have he (x : S) : x.val.val % 2^h = z.val := by
    have hz := (Finset.mem_filter.mp x.property).2
    have hu : 2^h ≤ q := by rw [hq]; exact Nat.le_mul_of_pos_left _ (by positivity)
    rw [hz,bottom,ZMod.val_natCast,Nat.mod_eq_of_lt ((Nat.mod_lt _ (by positivity)).trans_le hu)]
  have hp : Function.Injective p := by
    intro x y hh
    have hd : x.val.val / 2^h = y.val.val / 2^h := congrArg Fin.val hh
    apply Subtype.ext
    apply ZMod.val_injective
    have hx := Nat.mod_add_div x.val.val (2^h)
    rw [he,hd,← he y,Nat.mod_add_div] at hx
    exact hx.symm
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective p hp

theorem density (hq : q = 2^g * 2^h) (z : Q) :
    |(2:ℝ)^h * deviation (bottom h) z| ≤ 1 := by
  let l := (Finset.univ.filter fun x : Q ↦ z = bottom h x).card
  have hl : (l:ℝ) ≤ 2^g := by exact_mod_cast fiber hq z
  have ht : (𝔼 x, if z = bottom h x then (1:ℝ) else 0) = l / (Fintype.card Q:ℝ) := by
    rw [Fintype.expect_eq_sum_div_card,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  have ht' : NativeBias.deviation (bottom h) z =
      l / (Fintype.card Q:ℝ) - 1 / (Fintype.card Q:ℝ) := by
    rw [← ht]
    unfold NativeBias.deviation
    congr 1
    exact Finset.expect_congr rfl fun x _ ↦ by split <;> simp_all
  rw [ht',← sub_div,ZMod.card,hq,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
    ← mul_div_assoc, mul_comm ((2:ℝ)^g),mul_div_mul_left _ _ (by positivity)]
  rw [abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^g),div_le_iff₀ (by positivity),one_mul]
  have hh : (1:ℝ) ≤ 2^g := one_le_pow₀ (by norm_num)
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) l],by linarith⟩

theorem represents (hr : r ≤ h) : Representative r (bottom h : Q → Q) := by
  intro z
  obtain ⟨y,hy⟩ := bottom_rep h z
  obtain ⟨l,hl⟩ := pow_dvd_pow 2 hr
  exact ⟨l • y, by rw [← mul_smul,← hl,← hy]⟩

theorem power (hq : q = 2^g * 2^h) (hr : r+1 ≤ h) (hc : Room u (r+1) g b k)
    (J : JType) (hj : ∀ T z, Dual r (2^b) (J T z)) :
    (𝔼 x, |correlated (bottom h) J x - independentMean J x|) ≤ (1/2:ℝ)^k := by
  apply le_of_pow_le_pow_left₀ (show (2:ℕ)^(r+1) ≠ 0 by positivity) (by positivity)
  have he : (2:ℝ)^g * 2^h = (Fintype.card Q:ℝ) := by
    rw [ZMod.card,hq,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  exact (scaled_absolute _ (represents hr) _ _ he (by positivity) (density hq) J hj).trans
    (NativeCube.rate hc)

end

end FormalProof4FHE.LWE.GSWOneCircular.WordSwap
