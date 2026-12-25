module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionTermRotation

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionTermLayout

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

abbrev top : Index L := ⟨19,by decide +kernel⟩
abbrev bottom : Index R := ⟨9,by decide +kernel⟩

theorem topStart : start L = 15082 := by
  rw [start,leftPad,leftWidth]; rfl

theorem bottomStart : start R = 26727 := by
  rw [start,rightPad,rightWidth]; rfl

theorem topChild : fresh top = 14578 := by
  rw [fresh,WhirNativeFractionAuxInner.inner,leftPad,leftWidth]; rfl

theorem bottomChild : fresh bottom = 26363 := by
  rw [fresh,WhirNativeFractionAuxInner.inner,rightPad,rightWidth]; rfl

def reset (d : Data s) (f : Id d.bank → WhirPulled.Vector d.shape.extra) : Data s :=
  { d with bank := {d.bank with masked := f} }

def slot (rot : Bool) (off : ℕ) (mu z p y : K) (i : ℕ) :=
  childTerms (off+28*i) mu p z ++ operands (p*z) y rot i

variable (c : Chain s n m) (d : Data s)

def slotTerms (rot : Bool) (off : ℕ) (i : Row s) :=
  slot rot off (point c 0) z (power z c d i) (challenge c i).1 i.val

def side (rot : Bool) (off : ℕ) := joined (slotTerms z c d rot off)

set_option maxHeartbeats 50000 in
theorem resetAlias (b : Bank 0) (f : Id b → WhirPulled.Vector 0) (k : ℕ) :
    aliasTerms {b with masked := f} z k = aliasTerms b z k := by
  unfold aliasTerms
  apply congrArg joined
  funext i
  simp only [WhirNativeFractionAliasIndex.equalities,WhirNativeFractionAliasIndex.prior,
    WhirNativeFractionAliasIndex.sourceOff,WhirUsedSources.arity,WhirUsedSources.rep,
    WhirUsedSources.bucket]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionTermLayout
