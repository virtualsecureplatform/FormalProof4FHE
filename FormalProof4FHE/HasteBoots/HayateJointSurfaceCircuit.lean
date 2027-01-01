module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePrefix

@[expose] public section
/-! Assemble the typed circuit certificate from the successful verifier call and its ordinary Rust history. The remaining arithmetic, lookup and publication conditions concern only the ordinary circuit and the values passed across its boundary. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls
open NativeRootMessage (Digest)
open WhirProofBytes (Vec)
open NativeUsizeMessage (Usize)
open NativeBatch.Engine (Context)
open HayateDeferredStages (Slot tables queries original ntt)
open HayateDeferredLayout (Source)
open HayateStageOrder (Same)
open HayateLocations (Version)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 28000
set_option exponentiation.threshold 1024

variable {α β : Type} {n : ℕ} {p : HayateReadRows.Plan n} {b : Bool} {v : Version} {k : ℕ}
open HayateDesign (Setup)
open InputIndexedOracle (World)
open HayateRustEntry (Entry)
open HayateRustAccepted (Surface)
open HayateRustRun (Effects)
open HayateRustVerifiers (params setup gates)
open ByteOracle.Xof.Deferred (Request)
open Notice.Headers.Session (geometry)
open NativeTranscript (Transcript)
open Wire.Replay (Cursor)
variable {S : Type} {m : Model α} {fx : Effects α S} {f : Span α S} {i : Entry}
    {q : ByteOracle.Xof.Deferred.Request n} {a : Setup} {w : World}
    {pf : Vectors.Proof} {t : Cursor} {x y : Transcript} {c : Call α}
open HayateRustEntry (param resolver nandStatements Applied)
open HayateRustAccepted (Prepared Mapped Resolved)
open HayateRustRun (Run)
variable {s : Surface} {e : Trace α S} {u z : S}
    {obj : Setup → Bool → Value α}
open Circuit Circuit.Replay
open Notice (RoleReader Execution)
open ByteOracle.Xof.Deferred (load resume)
open Wire (Bytes)
variable {goal : Circuit.Statement k → Prop} {task : Spec (Vectors.index b) k goal}
    {claim : Circuit.Statement k} {view : S → HayateFlow.Cursor}
open ByteOracle.Xof.Deferred.Packed.Adaptive
variable {o : Opening n} {cursor : HayateFlow.Cursor}
open HayateReaderProgram (Step atStep machine)
open HayateCallList (asked)
open HayateRustTokens (Token)
open HayateXofReader (run)
variable {L : ℕ} {D E : Type} {j j' j'' : ℕ} {d d' d'' : D}
    {ts us : List Token} {xs ys : List Bytes} {out : Emission α S}
open Notice.Headers (Session)
open ByteOracle (Outer outer on_outer)
open ByteOracle.Xof (response)
open HayatePayload (Stream)
variable {h : Session v k} {rdr : RoleReader v b task} {small : k ≤ 1024}
    {op : Opening task.r} {doc : task.P} {page : Stream} {program : Reader L α D}
    {start : HayateFlow.Cursor}
open TranscriptFrame (lengthLimit)
open HayateConsistency (Log)
open HayateCallList (effective)
open NativeBatch.Engine.Context (before depth_of_mode)
variable {X : Type} {enc : X ↪ Bytes} {log : Log X}
open HayateProfiles (Tape)
open HayatePublicClaim (normal)
open CircuitFlow (Visit snapshot)
variable {addr : Fin task.schedule.length → Outer L}

namespace Opening.Verified
variable (pass : op.Verified obj a w view b v k f)

include pass in
theorem dimensions : (op.ctx a w).Dimensions :=
  pass.process.choose_spec.1.1.1.2.choose

def entry (small : k ≤ 1024) : HayateReadOpening.Entry task.r :=
  ⟨(NativeBatch.scenario (pass.valid small)).size,(NativeBatch.batch (pass.valid small)).req⟩

def checks (small : k ≤ 1024) (doc : task.P) (raw : List HayateProfiles.Tape) :=
  let role := task.role doc
  let z := Notice.execute task a doc raw
  role.retry z ∨ role.checks (pool a (Vectors.index b) 0) z (pass.entry small) ∧
    Sheet.matchesAt ((op.ctx a w).arrangement pass.dimensions) role z (pass.entry small)

structure Reading (small : k ≤ 1024) (rdr : RoleReader v b task) (h : Session v k)
    (claim : Circuit.Statement k) (doc : task.P) (page : Stream)
    (u : S) (ts : List Token) (xs : List Bytes) : Prop where
  draws : (view f.beforePCS).draws = (view u).draws + before task
  posts : Draws.posts small rdr h a w (view u) ts xs doc page
  arithmetic : pass.checks small doc (Draws.tapes w xs)
  register : task.register doc (Notice.execute task a doc (Draws.tapes w xs)) (normal v claim) page

theorem public_part (read : pass.Reading small rdr h claim doc page u ts xs)
    (pre : (List.ofFn (response L w ∘ addr)).take (before task) = Draws.tapes w xs)
    (d : (op.ctx a w).Dimensions) (val : NativeBatch.Valid op.request.stages op.proof) :
    (op.ctx a w).publicChecks val d doc (List.ofFn (response L w ∘ addr)) (normal v claim) page := by
  change pass.checks small doc _ ∧ task.register doc
    (Notice.execute task a doc (List.ofFn (response L w ∘ addr))) (normal v claim) page
  unfold checks
  rw [Draws.result pre]
  exact ⟨read.arithmetic,read.register⟩

theorem checked_with_roster
    (driver : program.Arrives w xs (argumentsAt f.pcs (view f.beforePCS)))
    (ops : Draws.Segment w (view u) ts (view f.beforePCS) xs)
    (init : Range.current enc log (view u)) (seen : CircuitFlow.Logged enc log w xs)
    (read : pass.Reading small rdr h claim doc page u ts xs)
    (order : Roster.order h b = List.ofFn op.request.plan.layout.commit)
    (limit : 2^27+L < lengthLimit) (room : Side.Bounds (pass.execution doc ts xs) L) :
    let e := pass.execution doc ts xs
    e.Checked rdr small h claim page op.bytes (view u) (addresses L task.schedule.length e.challenges) := by
  have events := ops.trace
  obtain ⟨draws,_⟩ := Draws.circuit events init seen ops.ordinary
    (driver.returned pass)
  have count := Nat.add_left_cancel (draws.symm.trans read.draws)
  have eq := pass.indexed_of_segment small driver ops init seen read.draws limit room
  dsimp only at eq ⊢
  refine ⟨pass.nested,events,pass.done,pass.room,ops.clear,pass.start,pass.profile.shape,
    pass.profile.cap,pass.profile.context,pass.profile.supplied,?_,
    pass.profile.schedule,eq,?_,?_⟩
  · have late := pass.profile.delayed
    cases b <;> exact ⟨order,late⟩
  · exact Draws.informed count eq read.posts
  exact pass.public_part read (Draws.front count eq)

theorem checked_of_segment (ok : f.Valid m fx b i)
    (driver : program.Arrives w xs (argumentsAt f.pcs (view f.beforePCS)))
    (ops : Draws.Segment w (view u) ts (view f.beforePCS) xs)
    (init : Range.current enc log (view u)) (seen : CircuitFlow.Logged enc log w xs)
    (read : pass.Reading small rdr h claim doc page u ts xs)
    (methods : Roster.Methods m) (sel : Profiled i v k)
    (num : gates b i f.call = k) (link : Roster.Linked h b i f.call)
    (limit : 2^27+L < lengthLimit) (room : Side.Bounds (pass.execution doc ts xs) L) :
    let e := pass.execution doc ts xs
    e.Checked rdr small h claim page op.bytes (view u) (addresses L task.schedule.length e.challenges) :=
  pass.checked_with_roster driver ops init seen read (pass.roster methods ok sel num link) limit room

theorem checked (ok : f.Valid m fx b i)
    (driver : program.Arrives w xs (argumentsAt f.pcs (view f.beforePCS))) (ops : History m fx out u f.beforePCS ts xs)
    (sem : Interprets m fx out view w) (labels : Draws.Released m fx out)
    (init : Range.current enc log (view u)) (seen : CircuitFlow.Logged enc log w xs)
    (read : pass.Reading small rdr h claim doc page u ts xs)
    (methods : Roster.Methods m) (sel : Profiled i v k)
    (num : gates b i f.call = k) (link : Roster.Linked h b i f.call)
    (limit : 2^27+L < lengthLimit) (room : Side.Bounds (pass.execution doc ts xs) L) :
    let e := pass.execution doc ts xs
    e.Checked rdr small h claim page op.bytes (view u) (addresses L task.schedule.length e.challenges) :=
  pass.checked_of_segment ok driver (Draws.segment ops sem labels) init seen read methods sel num
    link limit room

end Opening.Verified

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
