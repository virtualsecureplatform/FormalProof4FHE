module
public import FormalProof4FHE.HasteBoots.HayateJointEnginePoint

@[expose] public section
/-! Specialize the terminal service to the two argument
lists. Prove the entire plain path to the terminal comparison. -/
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

variable (g h : State) (a : Played)

def computed :=
  terminal c.stages (fieldOf g) (fieldOf h) (a.point.map value)
    (Rust.elems r c.pf.targets.val) (dim p)

def compareAt :=
  site 123 (Deferred.final c.ready (c.here a.next) (pointOf a.point)
    (elem (c.totalAt g h a)) (elem (c.computed g h a)))

theorem evaluate (ok : c.lengths) :
    c.read 33 [(c.terms h).cell,(c.boundWeights g a).cell,.flag p.layout.lift,c.multi,c.plain]
      .initial = some (elem (c.computed g h a),.initial) := by
  change some (elem (sparse _ _ p.layout.lift _ _),Record.initial) = _
  rw [terms,boundWeights,c.sparse_eq ok]
  rfl

theorem plain_path (mode : p.layout.lift = false) (ok : c.lengths) :
    c.machine.leads (c.atTerminal g h a) (c.compareAt g h a) := by
  let t := c.here a.next
  let z := pointOf a.point
  let sum := elem (c.totalAt g h a)
  let ws := c.boundWeights g a
  let out := elem (c.computed g h a)
  have first := plain_weights c.service c.ready Record.initial t z (c.terms h) sum ws
    (by change c.layouts = _; rw [layouts,mode]; rfl)
  have call := plain_terminal c.service c.ready Record.initial t z (c.terms h) sum ws
  have check := c.evaluate g h a ok
  simp only [multi,plain,mode,Bool.false_eq_true,↓reduceIte] at check
  have read := call.pass (y := (out,Record.initial)) (by exact check)
  exact first.trans (read.trans (plain_end c.service c.ready Record.initial t z sum out))

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
