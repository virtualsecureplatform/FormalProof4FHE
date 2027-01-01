module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceAliasResult
public import FormalProof4FHE.HasteBoots.HayateScalarRow
public import FormalProof4FHE.HasteBoots.HayateSourcePull

@[expose] public section
/-! Read an arbitrary submitted lane vector through a scalar high-variable fold. Padding of the incoming rows is unrestricted. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateGoldSix (K)
open HayateAtomic (F V)
open HayateBase (up)
open WhirProofBytes (Vec)
open WhirMultiProof (Raw baseValue)
open HayateDeferredWeights renaming point → fieldPoint, pair → fieldPair
open HayateDeferredBytes (Question)
open HayateScalarMatrix (later vector element mix)
open HayateScalarQuery (After Broadcast cube)
open HayateMatrix (Table)
open FlatMatrixFold (index index_succ_val)
open MatrixFold (Cube foldFirst)
open WhirSharedSumcheck renaming fold → stepRow, folds → foldRows
open HayateDeferredLayout (item Top expands)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

namespace Physical
variable {q : Question} {j : ℕ} {xs : List K} {phys parent : Vec Raw}

def lanes (v : Vec Raw) (n : ℕ) : V := fun i => baseValue (item v (8*n+i.val) 0)
def row (v : Vec Raw) (n : ℕ) : K := element (lanes v n)

theorem advance (x : K) (n : ℕ) (a : ℕ → V) :
    foldFirst (later x) (cube (n+1) a) = cube n (vector ∘ stepRow (element ∘ a) x) := by
  funext c
  simp only [foldFirst,cube,Fintype.sum_bool,index_succ_val,Function.comp_apply,later,
    HayateScalarMatrix.multiply,HayateScalarMatrix.add,mix,ite_true,Bool.false_eq_true,
    ite_false,Nat.add_zero,stepRow]
  congr 1
  ring

theorem tail (h : After q j xs) (a : ℕ → V) :
    element ((fieldPoint q xs.length j).fold (cube _ a)) = foldRows xs (element ∘ a) 0 := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    obtain ⟨e,after⟩ := HayateScalarQuery.head h
    change element ((fieldPoint q xs.length (j+1)).fold (foldFirst (fieldPair q j)
      (cube (xs.length+1) a))) = _
    rw [e,advance,HayateScalarQuery.tail after,HayateScalarMatrix.read]
    rfl

theorem high {l : HayateDeferredBytes.Layout}
    (form : Broadcast q xs) (size : xs.length = 21) (top : Top q l phys parent)
    (a : ℕ → V) (values : ∀ c, expands l phys c = a (index 3 c).val) :
    row parent 0 = foldRows (xs.drop 18) (element ∘ a) 0 := by
  have h : (fieldPoint q 3 15).fold (expands l phys) = lanes parent 0 := by
    funext i
    simpa only [lanes,Nat.mul_zero,Nat.zero_add] using top i
  have eq : expands l phys = cube 3 a := funext values
  have t := tail (HayateScalarRow.suffix (d := 18) form (by decide)) a
  rw [List.length_drop,size] at t
  rw [row,←h,eq]
  exact t

end Physical

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
