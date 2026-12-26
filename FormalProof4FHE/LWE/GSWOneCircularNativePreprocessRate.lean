import FormalProof4FHE.LWE.GSWOneCircularNativePreprocessFailure

/-! # From a preprocessing bound to negligible error on a translated column -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativePreprocess
open Prediction BooleanRestriction Filter
open scoped FormalProof4FHE ENNReal

section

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
open NativeWord (table column_slice bottom Accurate)
open NativeParity (accept Slice)
open NativePublic (bump)

variable {n m l u v t d a b r q w k M N : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "K" => Bits N
local notation "Pos" => Fin M
local notation "Test" => BatchTranscript (ZMod q) N M → ProbComp Bool
local notation "Sel" => Fin n ↪ Fin N

structure Space (n u v t d a b r w k : ℕ) : Prop where
  first : u ≤ n
  second : v ≤ u
  firstSpace : u * ((2*(8*t)+1)^d * t) ≤ n
  secondSpace : v * ((2*(t^2)+1) * t) ≤ u
  large : 2 ≤ t
  room : NativeCube.Room v (a*r+1) w (2*b) k

noncomputable def budget (m d l t r u v k : ℕ) :=
  (1/2:ℝ)^k + (1/2:ℝ)^k + l * fee m d t r u v

theorem budget_nonneg : 0 ≤ budget m d l t r u v k := by
  unfold budget fee
  positivity

def Local (m d l a b : ℕ) (j : Pos) (e : Sel) (F : Test) :=
  ∀ X, Slice j e X → Prepared m d l a b (fun x ↦ accept F (X x))

omit [NeZero q] in
theorem Local.shift {j : Fin M} {e : Fin n ↪ Fin N}
    {F : BatchTranscript (ZMod q) N M → ProbComp Bool}
    (h : Local m d l a b j e F) (Z : BatchTranscript Q N M) :
    Local m d l a b j e (NativePublic.shift Z F) :=
  fun _ hx ↦ h _ (hx.translate Z)

theorem accurate (hq : q = 2^w) (h : Space n u v t d a b r w k)
    (χ : ProbComp Q) (s : K) (j : Pos) (e : Sel) (F : Test) (hf : Local m d l a b j e F) :
    Accurate χ (a*r) (budget m d l t r u v k) s j e F := by
  intro Z
  refine uniform_average _ _ fun A ↦ iid_average _ _ _ fun y _ ↦ ?_
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (compare hq (uniform d t h.first h.second)
    (lift Q h.first h.second) h.room (table s e j (NativePublic.shift Z F) A y) ?_ ?_)
  · intro T z x
    exact ⟨ENNReal.toReal_nonneg,ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one⟩
  intro T z
  refine failure_mean h.first h.second h.firstSpace h.secondSpace h.large ?_ r
  exact hf.shift Z _ ((column_slice j e A (binaryEmbed s ᵥ* A + y) T).translate (bump j z))

end

/-! ## Choosing the two restriction sizes -/

section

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
open Mini.Remix (index_negligible)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open scoped Topology
open Polynomial (X)

def orderBound (a t : ℕ) := Nat.log 4 t / (a+1)

theorem order_size {a t : ℕ} (ht : 2 ≤ t) : 4^(a*orderBound a t+1) ≤ 4*t := by
  have he : a * orderBound a t ≤ Nat.log 4 t :=
    (Nat.mul_le_mul_right _ (Nat.le_succ a)).trans (Nat.mul_div_le _ _)
  rw [pow_succ']
  apply Nat.mul_le_mul_left
  exact (Nat.pow_le_pow_right (by decide) he).trans (Nat.pow_log_le_self _ (by omega))

theorem initial (a : ℕ) :
    negligible (fun i ↦ ENNReal.ofReal ((1/(i:ℝ))^orderBound a i)) := by
  rw [negligible_ofReal_iff (fun _ ↦ by positivity)]
  intro b
  have hs : Tendsto (fun i : ℕ ↦ 1 / (i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hs
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (4^((b+1)*(a+1)))] with i hi ht
  have hh : b+1 ≤ orderBound a i :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.le_log_of_pow_le (by decide) ht)
  have hi' : 0 < i := hi
  rw [one_div,inv_pow,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (show i^b * i ≤ i^orderBound a i by rw [← pow_succ]; exact Nat.pow_le_pow_right hi hh)

theorem tail_small (a d : ℕ) :
    negligible (fun i ↦ ENNReal.ofReal ((1/(depthBound d i:ℝ))^orderBound a (depthBound d i))) := by
  induction d with
  | zero => exact index_negligible (initial a)
  | succ d ih => exact index_negligible ih

def length (d i : ℕ) := depthBound (d+3) i
def orderAt (d a i : ℕ) := orderBound a (length d i)
noncomputable def columnError (d a m l i : ℕ) :=
  budget m d l (length d i) (orderAt d a i) ((i+1)^4) ((i+1)^3) i

theorem power_small (d h : ℕ) :
    negligible (fun i ↦ ENNReal.ofReal ((((i+1)^h : ℕ) : ℝ) * (1/2:ℝ)^length d i)) := by
  have he (i : ℕ) : ((X+1)^h : Polynomial ℕ).eval i = (i+1)^h := by simp
  have hp := scaled ((X+1)^h) (depth_negligible (d+3))
  simp_rw [he] at hp
  exact hp

theorem column_error_small (d a : ℕ) (P L : Polynomial ℕ) :
    negligible (fun i ↦ ENNReal.ofReal (columnError d a (P.eval i) (L.eval i) i)) := by
  have hp := depth_negligible (d+3)
  have hh := DiscreteGaussianTail.half_pow_negligible
  refine negligible_ofReal_add (negligible_ofReal_add hh hh) (scaled L ?_)
  refine negligible_ofReal_add (negligible_ofReal_add ?_ ?_) (negligible_ofReal_add ?_ ?_)
  · simpa [length] using scaled ((P+1)^d) hp
  · exact power_small d 4
  · exact tail_small a (d+3)
  · exact power_small d 3

theorem length_space (d c j : ℕ) (hj : j ≤ d+4) :
    ∀ᶠ i in atTop, c * (length d i)^j ≤ i+1 := by
  filter_upwards [depth_space (d+3) c] with i hi
  have ht : 1 ≤ length d i := le_trans (by decide : 1 ≤ 2) (depth_lower _ _)
  exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht hj)) hi

theorem first_fits (d : ℕ) :
    ∀ᶠ i in atTop, (i+1)^4 * ((2*(8*length d i)+1)^d * length d i) ≤ NativeWord.words i := by
  filter_upwards [length_space d (2 * 17^d) (d+1) (by omega)] with i hi
  let t := length d i
  have h : 2*(8*t)+1 ≤ 17*t := by have : 2 ≤ t := depth_lower _ _; omega
  rw [NativeWord.words,Nat.le_div_iff_mul_le (by decide)]
  calc
    _ ≤ (i+1)^4 * ((17*t)^d * t) * 2 := by gcongr
    _ = (2 * 17^d * t^(d+1)) * (i+1)^4 := by ring
    _ ≤ (i+1) * (i+1)^4 := Nat.mul_le_mul_right _ hi
    _ = (i+1)^5 := by ring

theorem second_fits (d : ℕ) :
    ∀ᶠ i in atTop, (i+1)^3 * ((2*(length d i)^2+1) * length d i) ≤ (i+1)^4 := by
  filter_upwards [length_space d 3 3 (by omega)] with i hi
  let t := length d i
  have ht : 2 ≤ t := depth_lower _ _
  have h : 2*t^2+1 ≤ 3*t^2 := by nlinarith
  calc
    _ ≤ (i+1)^3 * ((3*t^2)*t) := by gcongr
    _ = (3*t^3) * (i+1)^3 := by ring
    _ ≤ (i+1) * (i+1)^3 := Nat.mul_le_mul_right _ hi
    _ = (i+1)^4 := by ring

theorem abundant (d a : ℕ) :
    ∀ᶠ i in atTop, 4^(a * orderAt d a i + 1) * 8 ≤ i+1 := by
  filter_upwards [length_space d 32 1 (by omega)] with i hi
  have ht : 2 ≤ length d i := depth_lower _ _
  rw [pow_one] at hi
  exact (Nat.mul_le_mul_right 8 (order_size (a := a) ht)).trans (by omega)

theorem room (i r : ℕ) (h : 4^(r+1)*8 ≤ i+1) :
    NativeCube.Room ((i+1)^3) (r+1) (width i) (2 * width i) i := by
  have hw : width i + 2 * width i + i + 1 ≤ 8*(i+1)^2 := by
    change (i+1)^2 + 2*(i+1)^2 + i + 1 ≤ _
    nlinarith
  rw [NativeCube.Room,← mul_pow,show (2:ℕ)*2=4 by decide]
  calc
    _ ≤ 4^(r+1) * (8*(i+1)^2) := Nat.mul_le_mul_left _ hw
    _ = 4^(r+1)*8*(i+1)^2 := by ring
    _ ≤ (i+1)*(i+1)^2 := Nat.mul_le_mul_right _ h
    _ = _ := by ring

theorem ready (d a : ℕ) :
    ∀ᶠ i in atTop, Space (NativeWord.words i) ((i+1)^4) ((i+1)^3)
      (length d i) d a (width i) (orderAt d a i) (width i) i ∧
      NativeWord.Fits i (a * orderAt d a i) := by
  filter_upwards [first_fits d,second_fits d,abundant d a] with i hu hv ha
  have ht : 2 ≤ length d i := depth_lower _ _
  have h1 : (i+1)^4 ≤ NativeWord.words i :=
    le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hu
  have h2 : (i+1)^3 ≤ (i+1)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  exact ⟨⟨h1,h2,hu,hv,ht,room _ _ ha⟩,ha.trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.NativePreprocess
