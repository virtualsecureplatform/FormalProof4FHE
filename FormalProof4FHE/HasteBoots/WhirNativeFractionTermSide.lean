module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionTermLayout

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionTermSide

open WhirGoldFour (K basis)
open WhirOtp (Memory Terms eval block pad scaled joined eval_scaled eval_block eval_joined)
open WhirStageWeights (eval_append)
open WhirNativeFractionPbsVector (coeff const_eq cell_eq add_eq scale_eq total_eq)
open WhirNativeFractionAuxSplit (term)
open WhirNativeFractionAuxTop (limb)
open WhirNativeFractionAuxInner (parentRow fresh)
open WhirNativeFractionGateLocations (L R leftWidth rightWidth leftPad rightPad)
open WhirNativeFractionAliasTerms (aliasTerms)
open WhirGkrTerminal (Data Test equation offset point challenge req firstBit secondBit)
open WhirTerminalCircuit (Layout Region beginAt)
open WhirGkrLayout (Chain)
open WhirLookupRegistration (Setup)
open WhirLookupLayout (slots)
open WhirTopFraction (Row)
open WhirUsedSources (Bank Id source)
open WhirPulled (Query base pulled)
open WhirHonestNativeSchema (blind switchBank)
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section

variable {m n k h : ℕ} {s t : Setup} (a : Memory) (z : K)

open WhirNativeFractionTermSplit (endpoint aliases portion power parts)
open WhirNativeFractionTermFold (childTerms endFold extractColumn lastInputs)
open WhirNativeFractionTermColumns (operands rotation switching switchAt)
open WhirNativeFractionTermRotation (rotationAt)
open WhirNativeFractionTermRead (extract compress)
open WhirGkrTerminal (q start)
open WhirNativeFractionMultiTag (ordinal)
open WhirNativeFractionAliasTerms (compiled)
open WhirHonestNativeComparisons (br ks)
open WhirHonestNativeSchema (index)
open WhirHonestNativeSlots (brColumn ksColumn)
open WhirGkrLayout (Index)
variable (u : Fin 18 → Digest) (v : Fin 25 → Digest)

open WhirNativeFractionTermLayout (top bottom topStart bottomStart topChild bottomChild
    slot slotTerms side reset resetAlias)
variable (c : Chain s n m) (d : Data s)

def ColumnRule (rot : Bool) :=
  ∀ (a : Memory) (y p : K) (i : Row s),
    p * compress y (fun j => pad a (d.bank.off+4*j.val)) (d.columns (req i)) =
      eval a (operands p y rot i.val)

set_option maxHeartbeats 80000 in
theorem branch (j : Index s) (last : j.val + 1 = s.layers) (simple : (q c d).post = none)
    (empty : d.shape.extra = 0) (rot : Bool) (rule : ColumnRule d rot)
    (f : Id d.bank → WhirPulled.Vector d.shape.extra) :
    portion a z c (reset d f) =
      aliases a z c (reset d f) + eval a (side z c d rot (fresh j)) := by
  rw [parts,side,eval_joined]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [endFold _ _ _ _ _ _ (lastInputs c i j last).1,
    extract a c (reset d f) i simple empty]
  change eval a (childTerms (fresh j + 28*i.val) (point c 0) (power z c d i) z) +
    power z c d i * z * compress (challenge c i).1
      (fun j => pad a (d.bank.off + 4*j.val)) (d.columns (req i)) = _
  rw [rule,slotTerms,slot,eval_append]

theorem rotRule : ColumnRule (blind u) true := by
  intro a y p i
  let j := index br (req i)
  have loc : j.val = i.val := ordinal WhirNativeFractionGroups.rotation i
  have off : (blind u).bank.off = 15082 := (blind u).allocated.trans topStart
  rw [off,← loc]
  exact rotationAt a p y j

theorem switchRule : ColumnRule (switchBank v) false := by
  intro a y p i
  let j := index ks (req i)
  have loc : j.val = i.val := ordinal WhirNativeFractionGroups.switching i
  have off : (switchBank v).bank.off = 26727 := (switchBank v).allocated.trans bottomStart
  rw [off,← loc]
  exact switchAt a p y j

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionTermSide
