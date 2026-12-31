module
public import FormalProof4FHE.HasteBoots.HayateJointEnginePacket

@[expose] public section
/-! The last script of the circuit reads the suffix
allocated to BatchFold. All three final checks follow from the
deferred execution and the corresponding scalar tapes. -/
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

open HayateRepresentable (mapped serial)
variable {i : Fin 6} (b : c.Process) (v : Valid c.u c.pf) (raw : List HayateProfiles.Tape)

def atDepth (n : ℕ) : (scenario v).size.Sparse n r :=
  ⟨(batch v).req,sent n c.pf,(batch v).opened,v.terms,(batch v).queries,(batch v).width⟩

theorem depth_eq (n : ℕ) (depth : dim p = n) {t : Cursor} (run : c.verifies b t)
    (ok : b.safe (HayateDraws.take (dim p+2) raw)) :
    let tr := (c.atDepth v n).trace (HayateDraws.take (n+2) raw)
    tr.finalState.check ∧ tr.finalState.xs = List.ofFn (Rust.elems n b.supplied.val) ∧
      tr.opened = Rust.elems r c.pf.targets.val := by
  subst n
  exact c.sound b run v ok

def channelAt (i : Fin 6) (y : Word i r) : Circuit.Channel i r :=
  ⟨y,Rust.elems _ b.supplied.val,Rust.elems _ c.pf.targets.val⟩

theorem last_run (y : Word i r) :
    let x := c.channelAt b i y
    let t := c.atDepth v (stage i).K.log2
    let q := t.trace (HayateDraws.take ((stage i).K.log2+2) raw)
    (Circuit.Replay.last c.setup (scenario v).size x t).run raw =
      (Batch.entry q,q.finalState.check ∧ Batch.PointMatches q x.point ∧ x.values = q.opened) := by
  dsimp only
  rw [Circuit.Replay.last,mapped,Batch.program,mapped,HayateDraws.read]

theorem last_ok (y : Word i r) (depth : dim p = (stage i).K.log2)
    {t : Cursor} (run : c.verifies b t) (ok : b.safe (HayateDraws.take (dim p+2) raw)) :
    let x := c.channelAt b i y
    let z := (Circuit.Replay.last c.setup (scenario v).size x
      (c.atDepth v (stage i).K.log2)).run raw
    z.1 = ⟨(scenario v).size,(batch v).req⟩ ∧ z.2 := by
  obtain ⟨check,point,values⟩ := c.depth_eq b v raw _ depth run ok
  dsimp only
  rw [c.last_run b v raw y]
  exact ⟨rfl,check,point,values.symm⟩

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
