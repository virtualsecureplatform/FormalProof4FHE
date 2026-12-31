module
public import FormalProof4FHE.HasteBoots.HayateJointEngineLoad

@[expose] public section
/-! Relate the two early size tests and the plain
physical-row guard to the original vectors. Prove the sliced
targets successful whenever the dimensions match. -/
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

theorem counts_length (p : HayateReadRows.Plan r) : (counts p).len = p.count :=
  List.length_ofFn

theorem count_at (p : HayateReadRows.Plan r) (j : Fin p.count) :
    (counts p).get j.val = .word (p.layout.rows j) := by
  change ((List.ofFn p.layout.rows)[j.val]?.map Cell.word).getD .empty = _
  rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using j.isLt),List.getElem_ofFn]
  rfl

include c in
theorem width_fit : r < 2^64 := by
  rw [c.size]
  have h := c.width.isLt
  omega

theorem count_total : c.init.total = .present (.word r) := by
  change Deferred.count (counts p).len (counts p).get = _
  rw [counts_length,Deferred.count_eq _ _ (count_at p) (by rw [total_rows]; exact c.width_fit),
    total_rows]

def lengths := c.pf.rounds.val.length = dim p ∧ c.pf.targets.val.length = r

theorem lengths_iff :
    (c.init.a.rounds.len = dim p ∧ c.init.total = .present (.word c.init.a.targets.len)) ↔
      c.lengths := by
  rw [c.count_total]
  apply and_congr_right
  intro _
  constructor
  · intro h
    have eq := congrArg (fun x : Slot => x.field 0) h
    exact (Cell.word.inj eq).symm
  · intro eq
    change Cell.present (.word r) = Cell.present (.word c.pf.targets.val.length)
    rw [eq]

theorem no_rows : c.ready.a.physical.len = 0 ↔ c.pf.physical.val = [] :=
  List.length_eq_zero_iff

def split := splitTargets p c.job.targets.get

theorem split_eq (ok : c.lengths) : c.ready.splitOp = some (c.split.cell,r) := by
  have e : c.job.fields 3 = .vector r c.job.targets.get := by
    change Cell.vector c.pf.targets.val.length _ = _
    rw [ok.2]
  change opened (.data 0 c.job.fields) (counts p).len (counts p).get = _
  rw [counts_length]
  exact opened_eq _ _ _ _ _ e (count_at p) (total_rows p) c.width_fit

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
