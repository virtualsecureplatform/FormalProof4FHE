module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionMaskPlaced

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionMaskTrace

open WhirGoldFour (K)
open WhirOtp (Terms Memory block eval joined pad scaled wire rowPad eval_wire
  eval_scaled eval_joined eval_block)
open WhirStageWeights (eval_append Fits usable)
open WhirNativeFractionAuxTop (limb)
open WhirStageExecution (Trace)
open WhirStageReader (Spec Message Package check)
open WhirStageAllocation (leftSlot rightSlot)
open WhirStageWire (claim rows crosses)
open WhirNativeFractionAuxStage (masks)
open WhirNativeFractionAuxSplit (term)
noncomputable section

variable {p r : ℕ} (a : Memory) (z g : K) (off : ℕ)

open WhirNativeFractionMaskRows (Flat compiled bank)
open WhirNativeFractionMaskFlat (resized sampled retarget)
open WhirNativeFractionTermPackage (residual)
open WhirNativeFractionAuxTerminal (lifts)
open WhirLookupRegistration (Setup)
open WhirStageReader (resize make)
open InputIndexedOracle (World)
open NativeRootMessage (Digest)
variable {q n m k u : ℕ} {s t : Setup} {l : Spec p r} {h : Spec q u}

open WhirHonestStageRegistry (entry payloads)
open WhirHonestPackageSampler (Recipe assemble fill left right)
open WhirHonestStagePair (both)
open WhirHonestPhaseReplay (exec)
open WhirNativeFractionMaskPackage (traces)
open WhirNativeFractionStageView (props)
open WhirNativeFractionStageViewPair (viewed sample)
open WhirHonestLoop (Run)
open WhirForkExecution (Check)

variable (pr : Digest) (w : World) (x : Recipe l h s t n m k) (f : Check (Trace r × Trace u))

def Reads :=
  props w (both pr 9 a x.br x.ks) f (Prod.map Message.out Message.out)

theorem traceAt (obs : Reads a pr w x f) {out} {log : List NativeTranscript.Observation}
    (run : Run w f out log) : traces (entry pr 9 a w x) = out := by
  obtain ⟨msgs,hit,e⟩ := WhirNativeFractionStageViewPair.recover obs run
  have read : WhirGroundQueries.answer (both pr 9 a x.br x.ks) w = some msgs :=
    congrArg Prod.fst hit
  have agree : payloads pr 9 a w x = msgs := by rw [payloads,read]; rfl
  rw [entry,agree]
  have same := WhirHonestPackageWriter.payloads a (fill x msgs) (left x) (right x) x.flags
  unfold traces assemble
  rw [same.1,same.2]
  exact e

theorem replay {l : Spec 0 r} {h : Spec 0 u}
    (b : WhirHonestStageSampler.Plan l) (d : WhirHonestStageSampler.Plan h)
    {out} {log : List NativeTranscript.Observation}
    (run : Run w (both pr 9 a b d) out log) :
    Run w (sample pr a b d) (out.1.out,out.2.out) log := by
  obtain ⟨ans,path⟩ := viewed pr a b d w
  change exec _ _ = (some _,_) at run ⊢
  rw [run] at ans path
  exact Prod.ext ans path.symm

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionMaskTrace
