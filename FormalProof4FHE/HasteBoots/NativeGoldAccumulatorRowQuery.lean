module
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorDuplicate
@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeGoldAccumulatorRowQuery
open NativeGoldCoefficientsQuery (Pair)
open NativeGoldAccumulatorDuplicate (fold_block)
open NativeGoldTailSource (fold step)
open NativeGoldPackedMeaning (pairValue)
open NativeGoldAccumulatorArithmeticMiss (Flat)
open scoped Matrix
noncomputable section

def bitPair (bit : Bool) : Pair :=
  let zero : NativeGoldMatrix.Matrix := ⟨4,List.replicate 16 0⟩
  let one := NativeGoldMatrixWeights.identity 4
  if bit then ⟨zero,one⟩ else ⟨one,zero⟩

def digits : ℕ → ℕ → List Pair
  | 0,_ => []
  | n+1,row => bitPair (decide (row%2 ≠ 0)) :: digits n (row/2)

theorem selectBits_eq (c row : ℕ) (middle : List Pair) (position : ℕ) (front back : List Pair)
    (length : front.length = c+position) :
    NativeGoldAccumulatorQueries.selectBits 4 c row middle.length position (front++middle++back) =
      some (front++digits middle.length (row/2^position)++back) := by
  induction middle generalizing position front with
  | nil => simp [NativeGoldAccumulatorQueries.selectBits,digits]
  | cons head tail ih =>
    let bit := decide ((row/2^position)%2 ≠ 0)
    have unit : NativeGoldAccumulatorQueries.identity 4 = some (NativeGoldMatrixWeights.identity 4) := by decide +kernel
    have select : NativeGoldAccumulatorQueries.selector 4 bit (NativeGoldMatrixWeights.identity 4) = some (bitPair bit) := by
      cases bit <;> decide +kernel
    have replace : NativeGoldAccumulatorQueries.replace (front++(head::tail)++back) (c+position) (bitPair bit) =
        some ((front++[bitPair bit])++tail++back) := by
      simp [NativeGoldAccumulatorQueries.replace,←length,List.append_assoc]
    have next := ih (position+1) (front++[bitPair bit]) (by simp [length,Nat.add_assoc])
    simp only [List.length_cons,NativeGoldAccumulatorQueries.selectBits,unit,Option.bind_some]
    rw [select,Option.bind_some,replace,Option.bind_some,next]
    rcases Nat.mod_two_eq_zero_or_one (row/2^position) with h | h <;>
      simp [digits,bit,h,Nat.div_div_eq_div_mul,pow_succ,List.append_assoc]

private theorem zero_value : NativeGoldMatrixWeights.value 4 ⟨4,List.replicate 16 0⟩ = 0 := by
  funext r c
  have small : r.val*4+c.val < 16 := NativeGoldMatrixMeaning.address_bound 4 r c
  change NativeFieldRepresentation.goldValue ((List.replicate 16 (0 : NativeFieldRepresentation.GoldWord))[r.val*4+c.val]?.getD 0) = 0
  rw [List.getElem?_replicate,ite_eq_left small]
  rfl

theorem step_bit (row : ℕ) (source : Flat) (j : ℕ) :
    step 4 (bitPair (decide (row%2 ≠ 0))) source j = source (2*j+row%2) := by
  rcases Nat.mod_two_eq_zero_or_one row with h | h <;> rw [h]
  · change NativeGoldMatrixWeights.value 4 (NativeGoldMatrixWeights.identity 4) *ᵥ source (2*j) +
      NativeGoldMatrixWeights.value 4 ⟨4,List.replicate 16 0⟩ *ᵥ source (2*j+1) = source (2*j+0)
    rw [zero_value,NativeGoldMatrixWeights.identity_value,Matrix.one_mulVec,Matrix.zero_mulVec,add_zero,Nat.add_zero]
  · change NativeGoldMatrixWeights.value 4 ⟨4,List.replicate 16 0⟩ *ᵥ source (2*j) +
      NativeGoldMatrixWeights.value 4 (NativeGoldMatrixWeights.identity 4) *ᵥ source (2*j+1) = source (2*j+1)
    rw [zero_value,NativeGoldMatrixWeights.identity_value,Matrix.one_mulVec,Matrix.zero_mulVec,zero_add]

/-- Selecting a row folds its ten bits in native low-bit-first order. -/
theorem fold_digits (n row : ℕ) (source : Flat) (cell : ℕ) :
    fold 4 (digits n row) source cell = source (2^n*cell + row%2^n) := by
  induction n generalizing row source with
  | zero => simp [digits,fold,Nat.mod_one]
  | succ n ih =>
    simp only [digits,fold,ih,step_bit]
    congr 1
    rw [pow_succ,Nat.mul_comm (2^n) 2]
    rw [Nat.mod_mul (a := 2) (b := 2^n)]
    ring

/-- The calibrated endpoint query keeps the eight coefficient challenges and
the final half challenge and selects the requested row between them. -/
theorem endpoint_fold (shape : NativeGoldAccumulatorWire.Shape) (width : NativeUsizeMessage.Usize)
    (four : width.val = 4) (coeff : NativeGoldAccumulatorWire.coefficientVariables shape width = some 8)
    (rows : NativeGoldAccumulatorWire.rowVariables shape = 10)
    (front middle : List Pair) (last : Pair) (frontSize : front.length = 8) (rowSize : middle.length = 10)
    (row : ℕ) (small : row < 1024) (query : List Pair)
    (built : NativeGoldAccumulatorQueries.selectRow shape width (front++middle++[last]) row = some query)
    (source : Flat) :
    fold 4 query source 0 = step 4 last (fun half => fold 4 front source (1024*half+row)) 0 := by
  unfold NativeGoldAccumulatorQueries.selectRow at built
  rw [coeff,Option.bind_some,four,rows,←rowSize,selectBits_eq 8 row middle 0 front [last] (by simpa using frontSize)] at built
  cases Option.some.inj built
  simp only [pow_zero,Nat.div_one,NativeGoldTailSource.fold_append,fold]
  apply congrArg (fun f => step 4 last f 0)
  funext half
  rw [fold_digits,rowSize]
  change fold 4 front source (1024*half+row%1024) = _
  rw [Nat.mod_eq_of_lt small]

end
end FormalProof4FHE.HasteBoots.NativeGoldAccumulatorRowQuery
