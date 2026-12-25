module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionObserveDraw

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionObserveMain
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirGroundQueries (answer)
open WhirStageReader (Spec Message)
open WhirLiftCache (Groups)
open WhirMainInner (Readers schedule initial)
open WhirMainStages (opening)
open WhirHonestCompleteColumns (Data)
open WhirHonestCompleteHead (Source packet draw key nextState)
open WhirHonestCompleteChain (Generated root1 tail accepted)
open WhirHonestCompleteSegment (Ready)
open WhirHonestShift (claimed)
open WhirHonestStage (Result)
open WhirHonestPrepare (success)
open WhirMultiProof (Quartic extValue)
open InputIndexedOracle Filter Topology
open WhirSharedMachine (shared)
open WhirHonestAdaptivePlan (value)
open OracleProgram (Program)
open WhirMultiObserve (Seen)
open scoped Classical
noncomputable section

variable {A B : Type}

open WhirNativeFractionObserveStable (Stable program vector constant stream octets)

open WhirHonestCompleteMain (Trace wire row)
open WhirHonestCompleteMiddle (path)
open WhirHonestCompleteChain (second)
open WhirMainChecks (third)
open WhirHonestCompleteEnd (opening)
open WhirHonestShift (claimed)
variable {S R : Type} {q g m p r : ℕ} (pr : Digest) (grind : g = 17 ∨ g = 18)
    (base : Readers S R q) (ctx : Digest) (fuel : ℕ)
    (spec : Spec p r) (msg : Message spec) (G : Groups m r) (src : Data G)
    (a : ℕ → K) (tr : Trace)

theorem middle {b k d j : ℕ} (e : WhirMainFold.Edge S R q b k d j g)
    (level : ℕ) (out : WhirHonestStage.Result k) :
    Stable (fun w => path e a w level ctx out) :=
  WhirNativeFractionObserveDraw.opened _ _ _ _ _

theorem endProof (pre : Input) (out : WhirHonestExecute.Result 3) (nonce : WhirJointQueries.Nonce) :
    Stable (fun w => opening pr grind base ctx w a pre out nonce) :=
  WhirNativeFractionObserveDraw.last _ _ _ _

theorem lastStages : Stable (fun w => tail pr grind base ctx w a tr.y tr.z tr.final tr.nonce) := by
  intro w
  filter_upwards [middle ctx a (second pr grind base) 1 tr.y w,
    middle ctx (claimed a tr.y.out) (third pr grind base) 2 tr.z w,
    endProof pr grind base ctx (claimed (claimed a tr.y.out) tr.z.out)
      tr.z.out.reply.post tr.final tr.nonce w] with v h k eq
  simp only [tail,h,k,eq]

theorem complete (otp : Quartic) (veil : Fin 228 → Quartic) :
    Stable (fun w => wire pr grind base w ctx spec msg G src a tr otp veil) := by
  intro w
  filter_upwards [lastStages pr grind base ctx (row a tr) tr w,
    WhirNativeFractionObserveColumns.payload G src ctx (key tr.x) w,
    WhirNativeFractionObserveColumns.maskRoot G src ctx w] with v steps cols mask
  simp only [wire,steps,packet,cols,mask]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionObserveMain
