module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceGrowth

@[expose] public section
/-! Recover the verifier's challenge addresses from the ordinary query list and the nested verifier process. The only count supplied here is the change in the Rust circuit's draw counter. -/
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

namespace Draws

/-- Transcript facts needed for the circuit reader. They can be obtained from
a Rust execution or from a replay tied to the same recorded arguments. -/
structure Segment (w : World) (start : HayateFlow.Cursor) (ts : List Token)
    (stop : HayateFlow.Cursor) (xs : List Bytes) : Prop where
  trace : HayateRustTokens.Trace w start ts stop xs
  clear : ∀ t ∈ ts, HayateRustFrames.misses NativeBatch.parentLabel t
  ordinary : ∀ t ∈ ts, Draws.ordinary t

theorem segment (ops : History m fx out u z ts xs)
    (sem : Interprets m fx out view w) (labels : Released m fx out) :
    Segment w (view u) ts (view z) xs :=
  ⟨(ops.trace sem).1,(ops.trace sem).2,clean ops labels⟩

theorem select (eq : xs.length = n)
    (all : ∀ x ∈ xs, ∃ i, ByteOracle.outer L i = x) :
    xs = (List.ofFn (addresses L n xs)).map (ByteOracle.outer L) := by
  subst n
  have pick : ∀ i : Fin xs.length, ∃ j, ByteOracle.outer L j = xs.get i :=
    fun i => all _ (List.get_mem xs i)
  let indices := fun i => (pick i).choose
  have same : (ByteOracle.outer L) ∘ indices = xs.get := funext fun i => (pick i).choose_spec
  have eq : xs = (List.ofFn indices).map (ByteOracle.outer L) := by
    rw [List.map_ofFn,same,List.ofFn_get]
  rwa [addresses_eq indices eq]

theorem circuit {stop : HayateFlow.Cursor} {endValue : E} {code : Driver.Code L D E}
    (run : HayateRustTokens.Trace w start ts stop xs)
    (init : Range.current enc log start) (seen : CircuitFlow.Logged enc log w xs)
    (plain : ∀ t ∈ ts, ordinary t) (read : code.returns w endValue xs) :
    stop.draws = start.draws + (effective xs).length ∧
      ∀ x ∈ effective xs, ∃ i, ByteOracle.outer L i = x := by
  obtain ⟨top,es,r⟩ := init
  have state : CircuitFlow.Seen enc log start (es.flatMap HayateHistory.emit) := by
    unfold CircuitFlow.Seen
    rw [top]
    exact .root r
  obtain ⟨eq,dom⟩ := trace run state seen plain
  exact ⟨eq,fun x mem =>
    (on_outer _).mpr ⟨Range.bounded read (List.mem_filter.mp mem).1,dom _ mem⟩⟩

end Draws

namespace Opening.Verified
variable (pass : op.Verified obj a w view b v k f)

theorem length (small : k ≤ 1024) (num : (effective xs).length = before task) :
    (pass.execution doc ts xs).challenges.length = task.schedule.length := by
  have mode := pass.operand.mode
  have depth := depth_of_mode mode
  have len : task.schedule.length = before task + (NativeBatch.dim op.request.plan+2) := by
    rw [Spec.schedule,Circuit.Replay.bill,List.length_append,List.length_replicate,depth]
    rfl
  rw [len,Execution.challenges,List.length_append,List.length_map]
  exact congrArg₂ Nat.add num ((pass.execution doc ts xs).path.length (pass.valid small))

theorem indexed_of_segment (small : k ≤ 1024)
    (driver : program.Arrives w xs (argumentsAt f.pcs (view f.beforePCS)))
    (ops : Draws.Segment w (view u) ts (view f.beforePCS) xs)
    (init : Range.current enc log (view u)) (seen : CircuitFlow.Logged enc log w xs)
    (num : (view f.beforePCS).draws = (view u).draws + before task)
    (limit : 2^27+L < lengthLimit) (room : Side.Bounds (pass.execution doc ts xs) L) :
    let e := pass.execution doc ts xs
    e.challenges = (List.ofFn (addresses L task.schedule.length e.challenges)).map (ByteOracle.outer L) := by
  obtain ⟨count,domain⟩ := Draws.circuit ops.trace init seen ops.ordinary
    (driver.returned pass)
  dsimp only
  apply Draws.select (pass.length small (Nat.add_left_cancel (count.symm.trans num)))
  intro key mem
  exact (List.mem_append.mp mem).elim (domain _)
    (Growth.labels _ limit room.fork room.close _)

theorem indexed (small : k ≤ 1024)
    (driver : program.Arrives w xs (argumentsAt f.pcs (view f.beforePCS))) (ops : History m fx out u f.beforePCS ts xs)
    (sem : Interprets m fx out view w) (labels : Draws.Released m fx out)
    (init : Range.current enc log (view u)) (seen : CircuitFlow.Logged enc log w xs)
    (num : (view f.beforePCS).draws = (view u).draws + before task)
    (limit : 2^27+L < lengthLimit) (room : Side.Bounds (pass.execution doc ts xs) L) :
    let e := pass.execution doc ts xs
    e.challenges = (List.ofFn (addresses L task.schedule.length e.challenges)).map (ByteOracle.outer L) :=
  pass.indexed_of_segment small driver (Draws.segment ops sem labels) init seen num limit room

end Opening.Verified

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
