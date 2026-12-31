module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePublicKey

@[expose] public section
/-! Transport both root arrays from the public PBS input. The wired case goes through the inner proof before selecting its two role packets. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls
open HayateRustRun (Run Effects)
open HayateRustEntry (Entry)
open HayateRustAccepted (Surface submitted)
open HayateRustRoles (singleGate keySlot mainSlot)
open HayateRustVerifiers (packet setup comparisons gates)
open HayateDesign (Setup)
open HayateLocations (Version)
open InputIndexedOracle (World)
open NativeRootMessage (Digest)
open Values (item elements)
open Notice.Headers (Session)
open HayateParentBytes (initialCount carryCount)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

variable {α S : Type} {v : Version} {k : ℕ} {i : Entry} {s : Surface} {b : Bool}
    {m : Model α} {fx : Effects α S} {c : Call α} {e : Trace α S} {u z : S}
    {h : Session v k} {a : Setup} {w : World} {pk : HayateStatementWords.Key}

namespace Roster

structure Submitted (h : Session v k) (s : Surface) (proof : Value α) : Prop where
  left : Packet h true s.kind ((submitted s proof).get 1)
  right : Packet h false s.kind (((submitted s proof).get 1).get (keySlot s.kind))

end Roster

namespace Trace.Accepted
variable (run : e.Accepted m fx s c u z)
include run

theorem packets :
    packet true e.left.call = (submitted s (c.arg 3)).get 1 ∧
    packet false e.right.call = ((submitted s (c.arg 3)).get 1).get (keySlot s.kind) :=
  ⟨run.arguments.payloadArg,run.handoff.packet.trans
    (congrArg (·.get (keySlot s.kind)) run.arguments.payloadArg)⟩

theorem fields (sel : Profiled s.kind v k)
    (frames : KeyFields.Headers h e) (data : Roster.Submitted h s (c.arg 3)) :
    Roster.Linked h true s.kind e.left.call ∧ Roster.Linked h false s.kind e.right.call := by
  have left : Roster.Packet h true s.kind (packet true e.left.call) := by
    rw [run.packets.1]
    exact data.left
  have right : Roster.Packet h false s.kind (packet false e.right.call) := by
    rw [run.packets.2]
    exact data.right
  exact ⟨left.linked sel frames.main.main,right.linked sel frames.switch.roots⟩

end Trace.Accepted

namespace Both
open ByteOracle.Xof.Deferred.Packed (Suite)
variable {l : Circuit.Replay.Rotation k} {r : Circuit.Replay.Key k}
    {cfg : Suite l r} {rot : Opening l.r} {sw : Opening r.r}
    {obj : Setup → Bool → Value α} {view : S → HayateFlow.Cursor} {header : Session cfg.version k}
    (ok : Both cfg obj a w view m fx s c u z e rot sw)
include ok

theorem roots (methods : Roster.Methods m) (pub : Public m (c.arg 0) (c.arg 1))
    (inputs : Adaptation m) (reg : Registered s cfg.version k (c.arg 2))
    (frames : KeyFields.Headers header e) (data : Roster.Submitted header s (c.arg 3)) :
    Roster.order header true = List.ofFn rot.request.plan.layout.commit ∧
      Roster.order header false = List.ofFn sw.request.plan.layout.commit := by
  obtain ⟨main,key⟩ := ok.run.fields reg.profile frames data
  obtain ⟨n,g⟩ := ok.run.counts pub inputs reg
  exact ⟨ok.first.roster methods ok.run.rotation reg.profile n main,
    ok.second.roster methods ok.run.switching reg.profile g key⟩

end Both

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
