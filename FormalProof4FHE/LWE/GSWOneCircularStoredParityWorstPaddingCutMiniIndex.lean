import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlockConsequence

/-! # A smaller LWE parameter covering just the public samples -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
open Disclosure.Selective.Counts (radixSize)
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "r₀" => publicSamples k
local notation "Tbl" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "mag" => LatticeCrypto.centeredRepr
open TFHE.NoiseBounds
namespace Mini

def base := 2^(Nat.log 2 k / 12 + 1)
def indexAt := (base k)^7

theorem base_floor : 2 ≤ base k := by
  unfold base
  exact Nat.le_self_pow (by omega) _

theorem base_covers : k+1 ≤ base k ^ 12 := by
  unfold base
  rw [← pow_mul]
  exact (Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k)).trans
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem base_upper (hk : 0 < k) : base k ^ 12 ≤ 4096*k := by
  unfold base
  rw [← pow_mul, Nat.add_mul, pow_add, mul_comm]
  exact Nat.mul_le_mul_left 4096 ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (show Nat.log 2 k / 12 * 12 ≤ Nat.log 2 k by omega)).trans (Nat.pow_log_le_self _ hk.ne'))

theorem base_tends : Tendsto base atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b^12)] with i hi
  by_contra! h
  have := (Nat.pow_le_pow_left h.le 12).trans hi
  exact (Nat.not_succ_le_self i) ((base_covers i).trans this)

theorem index_tends : Tendsto indexAt atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [base_tends.eventually (eventually_ge_atTop b)] with i hi
  exact hi.trans (Nat.le_self_pow (by decide : 7 ≠ 0) _)


theorem index_below : ∀ᶠ i in atTop, indexAt i ≤ i := by
  filter_upwards [base_tends.eventually (eventually_ge_atTop 4096),
    eventually_ge_atTop 1] with i hi hp
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4096)
  have hh : 4096 ≤ base i ^ 5 := hi.trans (Nat.le_self_pow (by decide) _)
  exact (Nat.mul_le_mul_right (indexAt i) hh).trans (by
    rw [indexAt,← pow_add]
    exact base_upper i hp)

theorem index_square : 4*(k+1) ≤ indexAt k ^ 2 := by
  have h : 4 ≤ base k ^ 2 := Nat.pow_le_pow_left (base_floor k) 2
  refine (Nat.mul_le_mul h (base_covers k)).trans ?_
  rw [← pow_add,indexAt,← pow_mul]

theorem sample_room (hk : 1 ≤ k) : publicSamples k ≤ count (indexAt k) := by
  let l := indexAt k
  have hh : (k+1)^7 ≤ (l+1)^12 := by
    refine (Nat.pow_le_pow_left (base_covers k) 7).trans ?_
    rw [← pow_mul,show 12*7 = 7*12 by rfl,pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_succ l) _
  change publicSamples k ≤ publicSamples l + dimension l * ((dimension l + 1) * (l+1)^2)
  rw [dim_formula l]
  calc
    _ ≤ 4*(k+1)^7 := by
      unfold publicSamples GSWQuadraticPreimageParameters.growth
      rw [dim_formula]
      unfold scale
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
      ring_nf
      omega
    _ ≤ 4*(l+1)^12 := Nat.mul_le_mul_left 4 hh
    _ = 2*(l+1)^5 * (2*(l+1)^5 * (l+1)^2) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))).trans
      (Nat.le_add_left _ _)

structure LayoutFit (l m : ℕ) : Prop where
  rows : publicSamples k ≤ m
  bits : w ≤ width l
  cols : dimension l ≤ N
  below : l ≤ k

abbrev Fit (l : ℕ) := LayoutFit k l (count l)

theorem fits : ∀ᶠ i in atTop, Fit i (indexAt i) := by
  filter_upwards [index_below,eventually_ge_atTop 1] with i hi hk
  refine ⟨sample_room i hk,?_,?_,hi⟩
  · rw [Disclosure.Selective.Counts.high_width i hk]
    unfold width scale
    exact le_trans (by have := index_square i; omega : 2*(i+1) ≤ indexAt i ^ 2)
      (Nat.pow_le_pow_left (Nat.le_succ _) _)
  rw [dim_formula,dim_formula]
  gcongr

end Mini

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
