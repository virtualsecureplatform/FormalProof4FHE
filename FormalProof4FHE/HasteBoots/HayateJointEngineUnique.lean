module
public import FormalProof4FHE.HasteBoots.HayateJointEngineObserved

@[expose] public section
/-! A successful call determines a unique BatchFold process.
The native PBS layouts also force the role depth and the implicit row counts. -/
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

open Circuit Circuit.Replay
open HayateRepresentable (mapped serial)
open HayatePayload (Stream)
namespace Context
variable {i : Fin 6} {k : ℕ} {goal : Circuit.Statement k → Prop} {task : Spec i k goal}
    {plan : HayateReadRows.Plan task.r} (c : Context plan) (b : c.Process)
    (v : Valid c.u c.pf) (d : c.Dimensions) (body : task.P)
    (raw : List HayateProfiles.Tape) (claim : Circuit.Statement k) (page : Stream)

theorem unique (x y : Path W u pf parent) : x = y := by
  obtain ⟨g,h,gs,rs,ans,t,xs,b⟩ := x
  obtain ⟨g',h',gs',rs',ans',t',xs',b'⟩ := y
  cases Option.some.inj (gs.symm.trans gs')
  cases Option.some.inj (rs.symm.trans rs')
  cases Option.some.inj ((plays b).symm.trans (plays b'))
  rfl

theorem depth_of_mode {main : Bool} (mode : p.layout.lift = main) :
    dim p = (stage (Vectors.index main)).K.log2 := by
  rw [dim,mode]
  cases main <;> decide +kernel

theorem registered_defaults (v : Valid u pf)
    (explicit : p.layout.lift = true → u.explicit = true) (dense : ℕ) :
    Path.defaults u dense := by
  intro absent j
  cases h : p.layout.lift with
  | false => exact p.layout.single h j
  | true =>
    have isSome : u.layouts.isSome = true := v.layout.grouped.trans h
    obtain ⟨maps,eq⟩ := Option.isSome_iff_exists.mp isSome
    rw [layoutBytes,explicit h,ite_eq_left rfl,eq] at absent
    cases absent

theorem same_report {L : ℕ} {off : ℕ} {es : List HayateHistory.Event}
    {ns : Fin task.schedule.length → ByteOracle.Outer L} {e : Cursor}
    (v : Valid c.u c.pf) (ok : Fits c.u c.pf) (h : c.verifies b e)
    (len : (drawLog L es).length = off + before task)
    (endp : (drawLog L (b.completed es e.state)).drop off = List.ofFn ns) :
    ∀ z : c.Process, c.reports z ns off es := by
  intro z
  cases unique b z
  obtain ⟨d,_⟩ := h.1.1.2
  exact (c.report_at b v d ns ok len).mpr endp

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
