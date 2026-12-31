module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceAddresses

@[expose] public section
/-! The circuit's result and its message parser depend only on the XOF replies to its own requests. No opening response or precomputed address vector enters the circuit contract. -/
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

namespace Draws

def tapes (w : World) (xs : List Bytes) : List HayateProfiles.Tape :=
  (effective xs).map fun x => InputIndexedOracle.block w x 0 (576*8)

theorem front {tail : List Bytes} (count : (effective xs).length = before task)
    (eq : effective xs ++ tail = (List.ofFn addr).map (ByteOracle.outer L)) :
    (List.ofFn (response L w ∘ addr)).take (before task) = tapes w xs := by
  let answer := fun x => InputIndexedOracle.block w x 0 (576*8)
  change (List.ofFn (answer ∘ (ByteOracle.outer L ∘ addr))).take _ =
    (effective xs).map answer
  rw [←List.map_ofFn,←List.map_ofFn,←eq,List.map_append,←count]
  conv => lhs; arg 1; rw [←List.length_map (f := answer)]
  rw [List.take_left]

theorem result (prefixEq : (List.ofFn (response L w ∘ addr)).take (before task) = tapes w xs) :
    Notice.execute task a doc (List.ofFn (response L w ∘ addr)) =
      Notice.execute task a doc (tapes w xs) := by
  rw [←prefixEq]
  exact (HayateRepresentable.taken _ _ _ le_rfl).symm

def posts (small : k ≤ 1024) (rdr : RoleReader v b task) (h : Session v k)
    (a : Setup) (w : World) (start : HayateFlow.Cursor) (ts : List Token) (xs : List Bytes)
    (doc : task.P) (page : Stream) :=
  ∀ j < before task, ∀ key park, (effective xs)[j]? = some key → Visit w start ts j key park →
    let z := snapshot park key []
    h.frame small b z ∧ rdr.parser.transmitted a doc (tapes w xs) page z j

theorem informed {tail : List Bytes} (count : (effective xs).length = before task)
    (eq : effective xs ++ tail = (List.ofFn addr).map (ByteOracle.outer L))
    (posted : posts small rdr h a w start ts xs doc page) :
    h.informed small rdr.parser addr a w start ts doc page := by
  intro j lt park visit
  have key : (effective xs)[j.val]? = some (ByteOracle.outer L (addr j)) := by
    rw [←List.getElem?_append_left (l₁ := effective xs) (l₂ := tail) (by rwa [count]),
      eq,List.map_ofFn,List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact j.isLt),
      List.getElem_ofFn]
    rfl
  obtain ⟨header,sent⟩ := posted _ lt _ _ key visit
  refine ⟨header,?_⟩
  unfold Notice.Layout.transmitted at sent ⊢
  rw [result (front count eq)]
  exact sent

end Draws

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
