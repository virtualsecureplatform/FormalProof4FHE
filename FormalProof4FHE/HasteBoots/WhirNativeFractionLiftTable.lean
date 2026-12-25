module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionLiftRoute

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionLiftTable

open WhirGoldFour (K basis)
open NativeFields (Goldilocks)
open WhirOtp (Memory Terms eval block pad scaled joined eval_scaled eval_block eval_joined)
open WhirStageWeights (eval_append)
open WhirNativeFractionPbsVector (coeff add_eq scale_eq total_eq)
open WhirNativeFractionAuxSplit (term)
open WhirLiftSource (Rep Target Lift Pairs Rows physical merged check equation original entry expand)
open WhirPulled (Lane Vector Source lift base)
open WhirUsedSources (Bank Id source rep)
open WhirGkrTerminal (Data point)
open WhirGkrLayout (Chain)
open WhirLookupRegistration (Setup)
open MatrixFold (Cube foldAll)
open NativeRootMessage (Digest)
noncomputable section

variable {m n p u : ℕ} {s : Setup} (a : Memory) (z : K)

open WhirNativeFractionLiftRoute (Routed Route rotation switching atRow firstRow routeFold routed)
open WhirNativeFractionLiftCoeff (raw lanes)
open WhirNativeFractionLiftDual (dual form pulled)
open WhirNativeFractionGateLocations (L R)
open WhirNativeFractionTermLayout (reset)
open WhirNativeFractionTermNative (TopValues BottomValues)
open WhirHonestNativeSchema (blind switchBank)
open WhirHonestNativeComparisons (br ks)
open WhirNativeFractionMaskRows (geometric)
open ExtensionQuery (coefficients coefficients_encoded evaluate)

def sample (off : ℕ) : Option ℕ → K
  | none => 0
  | some j => pad a (off+j*4)

theorem encoded (off : ℕ) (i : Option ℕ) :
    atRow (p := 0) a off i = PaddedExtension.encode basis (sample a off i) := by
  cases i with
  | none => simp only [atRow,sample,map_zero]
  | some i =>
    funext j
    change a (off+i*4+j.val) = _
    refine Eq.trans ?_ (PaddedExtension.encode_left (padding := 0) basis (sample a off (some i)) j).symm
    simp only [sample,pad,LinearEquiv.apply_symm_apply]

def cell (i : ℕ) (b : Cube 3) :=
  sample a 29000 (rotation i (FlatMatrixFold.index _ b).val)

def triple (i : ℕ) (x y : K) :=
  (1-x)*(1-y)*pad a (29000 + firstRow i*4) +
  x*(1-y)*pad a (29000 + (firstRow i + 1)*4) +
  (1-x)*y*pad a (29000 + (firstRow i + 2)*4)

theorem three (i : ℕ) (q : Fin 3 → K) :
    evaluate 3 q (cell a i) = triple a i (q 0) (q 1) := by
  let u := fun k => pad a (29000 + (firstRow i+k)*4)
  let x := q 0
  let y := q 1
  let t := (1-y)*((1-x)*u 0+x*u 1) + y*((1-x)*u 2+x*0)
  change (1-q 2)*t + q 2*t = _
  unfold triple t x y u
  rw [Nat.add_zero]
  ring

theorem folded (i : ℕ) (q : Fin 3 → K) :
    routeFold a (coefficients (padding := 0) basis 3 q).toList 29000 rotation i =
      basis.equivFun (triple a i (q 0) (q 1)) := by
  have e := coefficients_encoded (padding := 0) basis q (cell a i)
  rw [PackedSumcheckSubclaim.Query.fold_eq_list,three] at e
  have read (k : K) : PaddedExtension.encode (padding := 0) basis k = basis.equivFun k := by
    funext j
    exact PaddedExtension.encode_left basis k j
  rw [read] at e
  refine Eq.trans ?_ e
  unfold routeFold
  apply congrArg
  funext b
  rw [encoded]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionLiftTable
