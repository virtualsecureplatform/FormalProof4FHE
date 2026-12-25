module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionLiftPackage

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionLiftPreserve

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

open WhirNativeFractionLiftRoute (Routed Route rotation switching moved)
open WhirStageReader (Spec Branch Package resize make)
open WhirHonestWorldReader (reader)
open WhirHonestChainWriter (Flags write)
open WhirHonestPointers (Plan)
open InputIndexedOracle (World)
variable {q r h k : ℕ} {d : Data s} {c : Chain s n m}
    {cfg : Spec d.shape.extra r}
    (b : Branch c d cfg) (low off : ℕ) (f : Route)

def Holds := Routed c d (WhirStageReader.lift b) low off f

theorem retarget (fresh : Chain s n m) (prev : Holds b low off f) :
    Holds (WhirHonestRequery.branch b fresh) low off f := by
  refine ⟨prev.depth,prev.start,fun i u => ?_⟩
  have old := prev.pos i (WhirHonestAddress.move (WhirHonestRechain.high b fresh) u)
  exact old.trans (congrArg (f i.val.val) (moved (WhirHonestRechain.high b fresh) u))

theorem initialized (pr : Digest) (fuel : ℕ) (w : World) (g : Spec q r)
    (e : q = d.shape.extra) (b : Branch c d (resize g e)) (prev : Holds b low off f) :
    Holds (WhirHonestReaderBranch.branch pr fuel w g e b) low off f := by
  subst q
  exact ⟨prev.depth,prev.start,prev.pos⟩

theorem replaced (msg : WhirStageReader.Message cfg) (prev : Holds b low off f) :
    Holds {b with payload := msg} low off f :=
  ⟨prev.depth,prev.start,prev.pos⟩

theorem written (x : Plan s r) (flags : Flags s) (prev : Holds b low off f) :
    Holds (WhirHonestRebind.branch a b x flags) low off f := by
  rcases s with ⟨keys,pos,_|k,fit⟩ <;> exact ⟨prev.depth,prev.start,prev.pos⟩

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionLiftPreserve
