module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceDrivers

@[expose] public section
/-! Join the two checked roles. The rotation close determines the switching start, including its restored parent and child count. Build a temporary consistency log internally. -/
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
open Wire (Bytes)
open HayatePayload (Stream)
open HayateRustTokens (Token)
open TranscriptFrame (lengthLimit)
open ByteOracle.Xof.Deferred.Packed (Suite Pair)
open ByteOracle.Xof.Deferred.Packed.Adaptive
variable {l : Circuit.Replay.Rotation k} {r : Circuit.Replay.Key k} {cfg : Suite l r}
    {L : ℕ} {D E : Type} {ctx : Contexts} {claim : Circuit.Statement k}
    {obj : Setup → Bool → Value α} {out : Emission α S} {view : S → HayateFlow.Cursor}
    {rot : Opening l.r} {sw : Opening r.r} {ts us : List Token} {xs ys : List Bytes}
    {header : Session cfg.version k} {doc : l.P} {doc' : r.P} {page : Stream}
variable {p : Drivers L α D E} {app : Bytes} {profile : Digest}

namespace Both
open Range (current idBytes entry entire)
variable (ok : Both cfg obj a w view m fx s c u z e rot sw)
    (methods : Methods obj a w view m fx out)
    (init : Initial cfg pk p.ctx a w m s c)
    (cursor : Began (view u) app profile)
    (limit : 2^27+L < lengthLimit)
    (first : History m fx out u e.left.beforePCS ts xs)
    (second : History m fx out e.left.stop e.right.beforePCS us ys)
    (start : ok.Started p pk doc ts xs ys)
    (room : ok.Fits L doc doc' ts xs us ys)
    (read : ok.RegisteredCalls claim pk header page doc doc' ts xs us ys)
include methods init cursor limit start room read

theorem checked_of_segments
    (front : Draws.Segment w (view u) ts (view e.left.beforePCS) xs)
    (back : Draws.Segment w (view e.left.stop) us (view e.right.beforePCS) ys) :
    let call := ok.pair header app profile doc doc' ts xs us ys
    call.Checked pk (shown L call []) claim page rot.bytes sw.bytes := by
  let left := ok.first.execution (b := true) (task := l) doc ts xs
  let all := xs ++ left.forkKey :: left.finishKey :: ys
  let log := entire w all
  have origin : current idBytes log (view u) := by
    rw [cursor.start]
    exact ⟨rfl,[],CircuitFlow.Regular.start _ _ cursor.fit cursor.main⟩
  have seen : CircuitFlow.Logged idBytes log w xs :=
    fun _ mem _ => entry (List.mem_append_left _ mem)
  have later : CircuitFlow.Logged idBytes log w ys :=
    fun _ mem _ => entry (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)))
  have profileOk := init.registered.profile
  obtain ⟨n,t⟩ := ok.run.counts init.publicData methods.adaptation init.registered
  obtain ⟨main,key⟩ := ok.run.fields profileOk read.key read.packet
  have rotOk := ok.first.checked_of_segment ok.run.rotation start.first front
    origin seen read.rotation methods.roots profileOk n main limit room.left
  have mid : current idBytes log left.finish :=
    Side.continued left rotOk limit room.left origin seen
      (entry (List.mem_append_right _ List.mem_cons_self))
      (entry (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have returned : left.finish = view e.left.stop := ok.first.closed (b := true) (task := l)
  rw [returned] at mid
  have swOk := ok.second.checked_of_segment ok.run.switching start.second back
    mid later read.switching methods.roots profileOk t key limit room.right
  refine ⟨cursor.fit,cursor.main,read.statement,read.key.repeated ok.run,
    read.key.honest ok.run init.key,?_,?_⟩
  · rw [cursor.start] at rotOk
    exact rotOk
  rw [←returned] at swOk
  exact swOk

include first second

theorem checked :
    let call := ok.pair header app profile doc doc' ts xs us ys
    call.Checked pk (shown L call []) claim page rot.bytes sw.bytes :=
  ok.checked_of_segments methods init cursor limit start room read
    (Draws.segment first methods.events methods.labels)
    (Draws.segment second methods.events methods.labels)

theorem accepts : (p.submit cfg obj a).accepts cfg pk a w claim := by
  have both := ok.checked methods init cursor limit first second start room read
  refine ⟨page,rot.bytes,sw.bytes,_,both,ok.ran init read.key start room,?_⟩
  exact (Submission.estimate both).trans room.calls

end Both

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
