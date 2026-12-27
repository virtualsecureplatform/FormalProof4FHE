import FormalProof4FHE.LWE.GSWOneCircularFreshLabelsSecurity
import FormalProof4FHE.LWE.GSWOneCircularPrecisionGatesDegree

/-! # Enough messages on a Hamming sphere with radius linear in the parameter -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FreshSphere
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open LeftoverHash (binarySubsetSum)
open Extrapolate (score)
open PairBalance (test)
open BinaryAux (compressedView)
open NativePublic (rowMask)
open NativeDiagonal (probe energy)
open DigitSlice (layer avg addAt)
open NativeMeasure (countAt)
open NativeHints (translated)

open NativeHints (upperPart body observeBody internalGap adjust record)
open RowColumn (price row panel bill)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open RowColumn (rate change branch compressed)
open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (sum_expect abs_mean)
open FreshEntropy (Source of_cap advice reserve error)
open NativeHints (Label as_message restore)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (observe blank toZero zero_bound)
open PrecisionGates (twoWidths twoWidths_fits)
open NativeShort (dist dif mem_dif)
open Switch.Slice.Partial.Graph.Owners.Combined.Active (size_eq)

/-! ## Cardinality bounds for Hamming spheres of possible GSW messages -/

section

variable {n : ℕ}

def sphere (s : Bits n) (r : ℕ) := Finset.univ.filter fun t ↦ dist s t = r

def flip (s : Bits n) (U : Finset (Fin n)) : Bits n :=
  fun i ↦ if i ∈ U then !(s i) else s i

theorem flip_eq (s : Bits n) (U : Finset (Fin n)) : dif s (flip s U) = U := by
  ext i
  cases hs : s i <;> by_cases hi : i ∈ U <;> simp [mem_dif,flip,hi,hs]

theorem flip_inv (s t : Bits n) : flip s (dif s t) = t := by
  funext i
  cases hs : s i <;> cases ht : t i <;> simp [flip,mem_dif,hs,ht]

theorem card (s : Bits n) (r : ℕ) : (sphere s r).card = n.choose r := by
  calc
    _ = (Finset.univ.powersetCard r : Finset (Finset (Fin n))).card := by
      refine Finset.card_bij' (fun t _ ↦ dif s t) (fun U _ ↦ flip s U) ?_ ?_
        (fun t _ ↦ flip_inv s t) (fun U _ ↦ flip_eq s U)
      · intro t ht
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Finset.mem_filter.mp ht).2⟩
      intro U hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        rw [NativeShort.dist,flip_eq]
        exact (Finset.mem_powersetCard.mp hu).2⟩
    _ = _ := by simp

theorem choose_lower {h b : ℕ} (hb : h*b ≤ n+1-h) : b^h ≤ n.choose h := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos h)
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  refine le_trans (Nat.mul_le_mul_right _ (Nat.factorial_le_pow h)) ?_
  rw [← mul_pow]
  exact le_trans (Nat.pow_le_pow_left hb _) (Nat.pow_sub_le_descFactorial n h)

theorem monotone {h j : ℕ} (hh : h ≤ j) (hj : j ≤ n/2) : n.choose h ≤ n.choose j := by
  induction j,hh using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj' ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left hj)

theorem band {h j : ℕ} (hh : h ≤ j) (hj : j + h ≤ n) : n.choose h ≤ n.choose j := by
  by_cases hm : j ≤ n/2
  · exact monotone hh hm
  rw [← Nat.choose_symm (by omega : j ≤ n)]
  exact monotone (by omega) (by omega)

end

/-! ## A radius linear in the parameter for the two-width assumption -/

section

def radius (k : ℕ) := 11*(k+1)
def order (k : ℕ) := Nat.log 2 (k+1)
def bits (k : ℕ) := 4*order k-4
def spare (k : ℕ) := (order k - 70)*(k+1)

theorem cost (k : ℕ) : Nat.clog 2 (dimension k+1) ≤ 5*order k + 7 := by
  rw [size_eq,Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  have ht := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self
    (by decide : 1 < 2) (k+1)).le 5
  change (k+1)^5 ≤ (2^(order k+1))^5 at ht
  rw [← pow_mul] at ht
  rw [show 5*order k+7 = (order k+1)*5+2 by omega,pow_add]
  have hp : 0 < 2^((order k+1)*5) := by positivity
  omega

theorem aux (k : ℕ) (hk : 4096 ≤ k) :
    2*twoWidths (atRoot k) ≤ 17*(k+1) := by
  have hs := Nat.sqrt_le k
  have hh : 48*Nat.sqrt k + 19 ≤ k := by
    by_cases hn : Nat.sqrt k ≤ 64
    · omega
    nlinarith
  rw [twoWidths,atRoot]
  nlinarith

theorem places (k : ℕ) (hl : 1 ≤ order k) : 16*2^bits k ≤ (k+1)^4 := by
  rw [show 16 = 2^4 by decide,← pow_add,bits,show 4+(4*order k-4) = order k * 4 by omega,
    pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _

theorem fits (k : ℕ) (hl : 1 ≤ order k) :
    radius k * 2^bits k + radius k ≤ dimension k := by
  have h := places k hl
  have hp : 0 < 2^bits k := by positivity
  rw [size_eq,radius,pow_succ (k+1) 4]
  rw [mul_right_comm 11,← Nat.add_mul,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem exponent (k : ℕ) (hk : 4096 ≤ k) (hl : 72 ≤ order k) :
    spare k + reserve k (twoWidths (atRoot k)) ≤ bits k * radius k := by
  have ha := Nat.mul_le_mul_right (twoWidths (atRoot k)) (cost k)
  have hb := Nat.mul_le_mul_left (5*order k+7) (aux k hk)
  have ht : 2*bits k * 11 ≥ (5*order k+7)*17+4+2*(order k - 70) := by
    unfold bits
    omega
  have hh := Nat.mul_le_mul_right (k+1) ht
  unfold spare reserve radius
  nlinarith only [ha,hb,hh]

theorem room : ∀ᶠ k in atTop, 2*radius k ≤ dimension k ∧
    2^spare k * 2^reserve k (twoWidths (atRoot k)) ≤ (dimension k).choose (radius k) := by
  filter_upwards [eventually_ge_atTop 4096,eventually_ge_atTop (2^72)] with k hk hl
  have ha : 72 ≤ order k := Nat.le_log_of_pow_le (by decide) (hl.trans (Nat.le_succ _))
  have hf := fits k (by omega)
  have hb := Nat.mul_le_mul_left (radius k) (Nat.one_le_two_pow : 1 ≤ 2 ^ bits k)
  rw [mul_one] at hb
  rw [← pow_add]
  refine ⟨by omega,le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (exponent k hk ha)) ?_⟩
  rw [pow_mul]
  exact choose_lower (by omega)

end

end FormalProof4FHE.LWE.GSWOneCircular.FreshSphere
