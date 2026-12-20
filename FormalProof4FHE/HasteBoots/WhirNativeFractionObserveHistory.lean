module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionObserveMint

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionObserveHistory
open InputIndexedOracle Filter Topology
open WhirSharedMachine (shared)
open WhirHonestAdaptivePlan (value)
open OracleProgram (Program)
open WhirMultiObserve (Seen)
open scoped Classical
noncomputable section

variable {A B : Type}

open WhirNativeFractionObserveStable (Stable program vector constant stream octets)

open WhirHonestReaderTape (recorded)
open WhirHonestPackageRun (InputPlan sample)
open WhirHonestStageRegistry (entry)
open WhirHonestStagePair (both)
open WhirFixedAssignment (Fixed)
open WhirPreludeCases (tape)

def withEvent (e : NativeTranscript.Observation) (p : A × List NativeTranscript.Observation) :=
  (p.1,e :: p.2)

theorem history (p : Program A) : Stable (fun w => (OracleProgram.run p (shared w)).run) := by
  induction p with
  | pure => exact constant _
  | start msg rest ih =>
    intro w
    filter_upwards [ih w] with v eq
    exact congrArg (withEvent (.start msg)) eq
  | read msg off len next ih =>
    intro w
    filter_upwards [octets msg off len w,ih (bytes w msg off len) w] with v eq same
    change withEvent (.output msg off (bytes v msg off len))
      (OracleProgram.run (next (bytes v msg off len)) (shared v)).run =
      withEvent (.output msg off (bytes w msg off len))
      (OracleProgram.run (next (bytes w msg off len)) (shared w)).run
    rw [eq,same]
  | hash msg next ih =>
    intro w
    filter_upwards [stream msg 0 64 w,ih (block w msg 0 64) w] with v eq same
    change withEvent (.hash msg (List.ofFn (block v msg 0 64)))
      (OracleProgram.run (next (block v msg 0 64)) (shared v)).run =
      withEvent (.hash msg (List.ofFn (block w msg 0 64)))
      (OracleProgram.run (next (block w msg 0 64)) (shared w)).run
    rw [eq,same]

variable (u : Fixed) (x : InputPlan u)

theorem captured : Stable (recorded u x) :=
  (history (sample u x)).map (fun s => tape s.2)

theorem stored :
    Stable (fun w => entry u.base.d u.base.fuel u.aux w x) := by
  intro w
  have fixed : Stable (fun v => WhirGroundQueries.answer (both u.base.d u.base.fuel u.aux x.br x.ks) v) :=
    program _
  filter_upwards [fixed w] with v eq
  simp only [entry,WhirHonestStageRegistry.payloads,eq]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionObserveHistory
