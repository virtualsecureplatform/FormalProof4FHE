module
public import FormalProof4FHE.HasteBoots.HayateJointEngineProcess

@[expose] public section
/-! The deferred entry on arbitrary proof vectors. A
normal Ok return is equivalent to the validated public statement,
directory resolution, the observed sampler path, the sparse check,
authentication, and the linked result. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign NativeFields
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open HayateSwitch.Source
open Wire Wire.Replay
open InputIndexedOracle (World)
open NativeTranscript (Transcript utf8)
open HayateReadRows (Plan)
open HayateRustChannel (Reader reply)
open HayateRustBatch (channel)
open NativeFieldVector (State)
open HayateDeferredOrder (Stage Stages)
open WhirProofBytes (Vec)
open Library Library.Deferred
set_option maxRecDepth 36000
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 1024

namespace NativeBatch.Engine

variable {r n j cap : ℕ} {w : Fin 1024} {p : HayateReadRows.Plan r}
    {pf : Vectors.Proof} {u : Input p} {W : World} {s t parent : Transcript}
    {ps : List (Sextic × Sextic)} {xs : List Reader} {as : List Sextic}

namespace Context
variable (c : Context p)

def guards :=
  c.gate ∧ c.admissible ∧ (p.layout.lift = false → c.pf.physical.val = [])

theorem all_guards : Deferred.guard c.machine c.entry c.guards c.preGamma := by
  cases mode : p.layout.lift with
  | false =>
    have eq : c.guards ↔ c.gate ∧ c.pf.physical.val = [] :=
      ⟨fun h => ⟨h.1,h.2.2 mode⟩,fun ⟨g,e⟩ => ⟨g,(g.1.1.2.2.2 mode).2,fun _ => e⟩⟩
    rw [eq,preGamma,mode]
    exact c.gate_guard.trans (c.plain_guard mode)
  | true =>
    have eq : c.guards ↔ c.gate ∧ c.admissible := by
      simp only [guards,mode,Bool.true_eq_false,false_implies,and_true]
    rw [eq,preGamma,mode]
    exact c.gate_guard.trans (c.lift_guard mode)

def conditions (out : Record) :=
  c.guards ∧ ∃ d : c.Dimensions, ∃ b : c.Process, c.successful b d out

theorem entry_iff (out : Record) :
    c.machine.agrees c.entry .absent out (c.conditions out) := by
  apply c.passed_guard c.all_guards
  intro ok
  obtain ⟨d,_⟩ := ok.1.2
  apply (c.gamma_run d ok.1.1.2 out).change
  exact ⟨fun h => ⟨d,h⟩, fun ⟨_,h⟩ => h⟩

theorem accepts_iff (t : Cursor) (s v : Transcript) :
    c.accepts t s v ↔ c.conditions (.returned t s v) :=
  c.entry_iff _ _

theorem validated (ok : c.guards) (bound : c.stages.total ≤ 320*1024+96) :
    Valid c.u c.pf := by
  refine ⟨ok.2.2,ok.2.1,?_,ok.1.1.2.1,ok.1.1.2.2⟩
  rw [stages,dite_eq_left ok.2.1] at bound
  exact bound

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
