import FormalProof4FHE.LWE.GSWOneCircularReadGatesFinite

/-! # A concrete walk schedule and count of adaptive pair records -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.ReadRate

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open TFHE.NoiseBounds

open StoredParity.Circuit (Circular)
open NativeHints (genuine_body advantage_eq as_message)
open GSWQuadraticPreimage (splitEquiv)
open GSWMixedStoredView
open JointCompression (joint privateAt)
open NativeHints (record adjust body upperPart relevant address Label)
open BoundedMoment
open JointCompression (Close)
open PairBalance (test)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (smaller square_bound)
open NativeHints (penalty)

open NativeDiagonal (probe)
open DigitSlice (layer avg)
open RowColumn (panel rate branch compressed)
open FreshEntropy (atStep before)
open LocalReserve (average total triangle convex selection)

open FreshSphere (flip flip_eq sphere)
open CountTails (balance loss hits radix exponent bits)
open InsideKey (restrict assemble)
open ProjectionTest (Near Private Energy label pooled)

open SparseClique (few supports center encode identity changeGap shift translate)
open HiddenPositions (Choices Enough risk reachNear reachFar)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshSphere (order)

open BlockChoice (countAt cells hint support secret Draw)
open MarkedCells (capacity covers picked hit Pairs)
open SparseFlip (indicator)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (levelRow gadgetBlock signal_product)
open SparseClique (slope direction cross)

open PairRecord (active trim)
open NativeMarks (keep)

open NativeRecord (Records effect put)

open Tangent.Clique.Direct.Reorder.Block
open Sketch (accept)
open AdaptiveProjection (difference)

open ReadFilter (Thin rest Pass Sparse)
open NativeAdaptive (counter)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (adder)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (index_negligible)

/-! ## A concrete read budget at the native parameters -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "L" => order k
local notation "A" => twoWidths (atRoot k)

def groups := 24 * (k+1)
def alphabet := (k+1)^3
def window := k+1
def depth := 192 * (Nat.sqrt k+1)
def rounds := Nat.sqrt k / 1024
def extra := rounds k / (32*(L+1))
def allowance := 2*(k+1)
def symbols := rounds k / 2

theorem area (hk : 4096 ≤ k) : groups k * alphabet k ≤ N := by
  rw [groups,alphabet,Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
  have hh := Nat.mul_le_mul_right ((k+1)^4) (show 24 ≤ 2*(k+1) by omega)
  linarith only [hh]

theorem spectrum : 48*(groups k)^2 ≤ (depth k)^2*window k := by
  unfold groups depth window
  have ht := Nat.mul_le_mul_right (k+1) (Nat.lt_succ_sqrt' k)
  nlinarith only [ht]

theorem steps : 2 * (depth k * rounds k) + rounds k ≤ k := by
  have ha := Nat.mul_le_mul_left (Nat.sqrt k+1)
    (show 1024 * rounds k ≤ Nat.sqrt k by unfold rounds; omega)
  have hb := Nat.sqrt_le k
  have hc := Nat.sqrt_le_self k
  unfold depth
  have hh : 1024 * rounds k ≤ Nat.sqrt k := by unfold rounds; omega
  nlinarith only [ha,hb,hc,hh]

theorem count : window k + depth k * rounds k ≤ allowance k := by
  have := steps k
  unfold window allowance
  omega

theorem labels (hk : 4096 ≤ k) :
    RecordEnergy.Fits k (groups k) (alphabet k) (allowance k) ((N+1)^A) := by
  have hp : 1 ≤ k+1 := by omega
  have hn : N+1 ≤ (k+1)^6 := by
    rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq,pow_succ (k+1) 5]
    have := Nat.one_le_pow 5 (k+1) (by omega)
    nlinarith
  have ha := FreshSphere.aux k hk
  have he : 6*A + (3*allowance k+1) + 2*k ≤ 3*groups k := by
    unfold allowance groups
    omega
  unfold RecordEnergy.Fits alphabet
  have ht : 2 ≤ k+1 := by omega
  refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hn A)
    (Nat.mul_le_mul le_rfl ht)) (Nat.pow_le_pow_left ht (2*k))).trans ?_
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_succ,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right hp he

end

/-! ## Paying for all records and all terms of the walk -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "L" => order k
local notation "tiny" => (1/2:ℝ)^k

theorem supply : (k+1)^10 ≤ (dimension k).choose 2 := by
  rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq,Nat.choose_two_right]
  let z := (k+1)^5
  have h₁ : 1 ≤ z := by unfold z; exact Nat.one_le_pow _ _ (by omega)
  rw [show 10 = 5*2 from rfl,pow_mul]
  change z^2 ≤ 2*z*(2*z-1)/2
  rw [Nat.le_div_iff_mul_le (by decide)]
  have hh : z ≤ 2*z-1 := by omega
  nlinarith

theorem read : extra k ≤ (dimension k).choose 2 := by
  have hu : rounds k ≤ k := by have := steps k; omega
  exact (Nat.div_le_self _ _).trans (hu.trans
    ((Nat.le_succ k).trans ((Nat.le_self_pow (by decide : 10 ≠ 0) _).trans (supply k))))

theorem records :
    (PairRecord.choices N (extra k)).card ≤ 2^symbols k := by
  have hc : N ≤ 2^(5*L+7) := by
    exact (Nat.le_succ _).trans ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) (FreshSphere.cost k)))
  refine (PairRecord.few _ _ (read k)).trans ?_
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left hc 2) _)).trans ?_
  rw [← pow_mul,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hn : 32*(L+1) * extra k ≤ rounds k := Nat.mul_div_le _ _
  rw [symbols,Nat.le_div_iff_mul_le (by decide)]
  nlinarith only [hn,Nat.zero_le (extra k),Nat.zero_le (L*extra k)]

noncomputable def cost :=
  PairRecord.price N (extra k) (depth k) (rounds k) tiny

theorem raw (T l j u : ℕ) (ht : T ≤ 2^u) (hj : 2*u ≤ j) (hw : 2*l+j ≤ k) :
    (T:ℝ) * (2*((l:ℝ)+1)/2^j + 2*4^l*tiny) ≤
      (2*((k:ℝ)+2)) * (1/2:ℝ)^u := by
  have ha : (T:ℝ) * 2^u ≤ 2^j := by
    exact_mod_cast (Nat.mul_le_mul_right (2^u) ht).trans (by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
  have hb : (T:ℝ) * 4^l * 2^u ≤ 2^k := by
    have hm : (4:ℝ)^l * 2^j ≤ 2^k := by
      rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hw
    rw [mul_comm (T:ℝ),mul_assoc]
    exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans hm
  have hl : (l:ℝ) ≤ k := by exact_mod_cast (show l ≤ k by omega)
  have he : (T:ℝ) * (2*((l:ℝ)+1)/2^j) ≤ 2*((k:ℝ)+1)/2^u := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = (2*((l:ℝ)+1)) * ((T:ℝ)*2^u) := by ring
      _ ≤ _ := mul_le_mul (by linarith) ha (by positivity) (by positivity)
  have hf : (T:ℝ) * (2*4^l*tiny) ≤ 2/2^u := by
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hb]
  rw [mul_add]
  refine (add_le_add he hf).trans_eq ?_
  rw [div_pow,one_pow]
  ring

theorem cost_le : cost k ≤ (2*((k:ℝ)+2)) * (1/2:ℝ)^symbols k := by
  have hs : 2*symbols k ≤ rounds k := Nat.mul_div_le _ _
  have hu := raw k _ _ _ _ (records k) hs (steps k)
  simpa only [cost,PairRecord.price,WalkLocal.price,WalkFilter.toll,Nat.cast_mul] using hu

end

end FormalProof4FHE.LWE.GSWOneCircular.ReadRate
