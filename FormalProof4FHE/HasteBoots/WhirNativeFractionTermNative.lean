module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionTermSide

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionTermNative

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

open WhirNativeFractionTermSide (branch rotRule switchRule)
open WhirNativeFractionAuxTerminal (terminals)
open WhirGkrCircuit (Plan)
open WhirNativeFractionTermSplit (sides)

theorem topFirst (c : Chain L n m) (base : c.stage.loc.eqBase = 0) :
    beginAt c+1 = 95 := by
  rw [beginAt,base,leftWidth]; rfl

theorem bottomFirst (c : Chain R n m) (base : c.stage.loc.eqBase = 2^18) :
    beginAt c+1 = 262204 := by
  rw [beginAt,base,rightWidth]; rfl

abbrev TopValues := Fin 18 → WhirPulled.Vector 0
abbrev BottomValues := Fin 25 → WhirPulled.Vector 0

set_option maxHeartbeats 100000 in
theorem left (c : Chain L n m) (base : c.stage.loc.eqBase = 0) (f : TopValues) :
    portion a z c (reset (blind u) f) =
      eval a (aliasTerms (blind u).bank z 95) + eval a (side z c (blind u) true 14578) := by
  rw [branch a z c (blind u) top rfl rfl rfl true (rotRule u) f,topChild]
  have h := compiled (m := m) {(blind u).bank with masked := f} a z (beginAt c+1)
    (q c (reset (blind u) f))
  refine congrArg (· + eval a (side z c (blind u) true 14578)) ?_
  have e := h.trans (congrArg (eval a) (resetAlias z (blind u).bank f (beginAt c+1)))
  have h' : aliases a z c (reset (blind u) f) = eval a (aliasTerms (blind u).bank z (beginAt c+1)) := e
  rw [topFirst c base] at h'
  exact h'

set_option maxHeartbeats 100000 in
theorem right (c : Chain R n m) (base : c.stage.loc.eqBase = 2^18) (f : BottomValues) :
    portion a z c (reset (switchBank v) f) =
      eval a (aliasTerms (switchBank v).bank z 262204) + eval a (side z c (switchBank v) false 26363) := by
  rw [branch a z c (switchBank v) bottom rfl rfl rfl false (switchRule v) f,bottomChild]
  have h := compiled (m := m) {(switchBank v).bank with masked := f} a z (beginAt c+1)
    (q c (reset (switchBank v) f))
  refine congrArg (· + eval a (side z c (switchBank v) false 26363)) ?_
  have e := h.trans (congrArg (eval a) (resetAlias z (switchBank v).bank f (beginAt c+1)))
  have h' : aliases a z c (reset (switchBank v) f) =
      eval a (aliasTerms (switchBank v).bank z (beginAt c+1)) := e
  rw [bottomFirst c base] at h'
  exact h'

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionTermNative
