module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceRows
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadSubmission

@[expose] public section
/-! Construct the deferred execution and its reader return from the argument frame, ordinary call history and actual PCS return. The proof representation is serialized only after it is identified with the submitted field. -/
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

namespace Opening.Verified

variable (pass : op.Verified obj a w view b v k f)

def execution (doc : task.P) (ts : List Token) (xs : List Bytes) : Execution task a w where
  request := op.request
  body := doc
  tokens := ts
  calls := xs
  stop := view f.beforePCS
  proof := op.proof
  path := pass.process.choose
  result := op.result
  parent := op.parent
  child := op.child

theorem closed : (pass.execution doc ts xs).finish = view f.stop :=
  pass.stop.symm

theorem nested : (pass.execution doc ts xs).nested op.bytes :=
  ⟨Vectors.roundtrip _,pass.raw⟩

theorem entered : (pass.execution doc ts xs).accepts op.bytes :=
  ⟨Vectors.roundtrip _,pass.passed⟩

include pass

theorem valid (small : k ≤ 1024) : NativeBatch.Valid op.request.stages op.proof := by
  obtain ⟨_,checks,_⟩ := pass.process
  exact (op.ctx a w).validated checks.1
    (RoleReader.bounded small pass.profile.shape pass.profile.schedule checks.1.2.1)

theorem roster (methods : Roster.Methods m) (ok : f.Valid m fx b i)
    (sel : Profiled i v k) (num : gates b i f.call = k)
    (link : Roster.Linked h b i f.call) :
    Roster.order h b = List.ofFn op.request.plan.layout.commit := by
  have eq := pass.roots.symm.trans (Roster.result ok methods)
  rw [num,link.ordered sel] at eq
  exact Values.roots_injective eq.symm

theorem group (methods : Roster.Methods m) (ok : f.Valid m fx b i)
    (sel : Profiled i v k) (num : gates b i f.call = k)
    (link : Roster.Linked h b i f.call) :
    (pass.execution doc ts xs).grouped h := by
  have eq := pass.roster methods ok sel num link
  have tail := pass.profile.delayed
  cases b <;> exact ⟨eq,tail⟩

theorem served (ok : f.Valid m fx b i)
    (driver : program.Starts m fx out view w u)
    (ops : History m fx out u f.beforePCS ts xs) :
    (program.code obj a b v k task.r).returns w
      (Side.beginAt (pass.execution doc ts xs) op.bytes) xs :=
  driver.returned ops ok pass

end Opening.Verified

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
