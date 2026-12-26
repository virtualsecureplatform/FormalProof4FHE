module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionTermNative

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionTermPackage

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

open WhirNativeFractionTermNative (TopValues BottomValues left right)
open WhirStageReader (Spec Package make check)
open WhirNativeFractionAuxTerminal (lifts)
open WhirNativeFractionAuxStage (masks)
open WhirNativeFractionAuxView (pending)

def identities :=
  aliasTerms (blind u).bank z 95 ++ aliasTerms (switchBank v).bank z 262204

def column (p : Plan L R n m k) :=
  identities z u v ++ side z p.left (blind u) true 14578 ++
    side z p.right (switchBank v) false 26363

structure Native (w : Layout L R n m k) : Prop where
  top : ∃ f : TopValues, w.left.data = reset (blind u) f
  bottom : ∃ f : BottomValues, w.right.data = reset (switchBank v) f

theorem folded (w : Layout L R n m k) (h : Native u v w)
    (lo : w.plan.left.stage.loc.eqBase = 0) (hi : w.plan.right.stage.loc.eqBase = 2^18) :
    terminals a z w = eval a (column z u v w.plan) := by
  obtain ⟨f,hf⟩ := h.top
  obtain ⟨g,hg⟩ := h.bottom
  rw [sides,hf,hg,left a z u _ lo,right a z v _ hi,column,identities,
    eval_append,eval_append,eval_append]
  ac_rfl

variable {pl pr rl rr : ℕ} {l : Spec pl rl} {r : Spec pr rr}

def residual (w : Package l r s t n m k) := lifts a z (make w) +
  masks a z w.job w.space (check _ w.left.payload) (check _ w.right.payload)

theorem summed (w : Package l r L R n m k) (h : Native u v w.job.layout)
    (lo : w.job.layout.plan.left.stage.loc.eqBase = 0)
    (hi : w.job.layout.plan.right.stage.loc.eqBase = 2^18) :
    pending w a z = eval a (column z u v w.job.layout.plan) + residual a z w := by
  rw [pending,folded a z u v _ h lo hi]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionTermPackage
