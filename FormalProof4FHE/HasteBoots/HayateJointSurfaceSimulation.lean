module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceDrive

@[expose] public section
/-! Induct from local execution of each ordinary method to the front reader. Stop at the PCS call using only its actual operands, before assuming its return. -/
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

namespace Reader
variable {p : Reader L α D} {rel : S → ℕ → D → Prop} {endState : S}

structure Simulates (p : Reader L α D) (m : Model α) (fx : Effects α S)
    (out : Emission α S) (view : S → HayateFlow.Cursor) (w : World)
    (rel : S → ℕ → D → Prop) : Prop where
  method : ∀ name c u z ts xs, name ≠ verifyProjected → m.primitive name c →
    fx.leaf name c u z → out name c u z ts xs →
    ∀ j d, rel u j d → ∃ j' d', p.Block w j d j' d' xs ∧ rel z j' d'
  dispatch : ∀ c u z, m.primitive verifyProjected c → fx.leaf verifyProjected c u z →
    ∀ j d, rel u j d → p.atPCS d = some (argumentsAt c (view u))

def Starts (p : Reader L α D) (m : Model α) (fx : Effects α S)
    (out : Emission α S) (view : S → HayateFlow.Cursor) (w : World) (u : S) :=
  ∃ rel, p.Simulates m fx out view w rel ∧ ∃ d, p.init = some d ∧ rel u 0 d

theorem Simulates.history (h : p.Simulates m fx out view w rel)
    (steps : History m fx out u z ts xs) (init : rel u j d) :
    ∃ j' d', p.Block w j d j' d' xs ∧ rel z j' d' := by
  induction steps generalizing d j with
  | nil => exact ⟨_,_,.nil _ _,init⟩
  | cons ordinary result op send _ ih =>
    obtain ⟨j',d',block,live⟩ := h.method _ _ _ _ _ _ ordinary result op send _ _ init
    obtain ⟨_,_,suffix,final⟩ := ih live
    exact ⟨_,_,block.append suffix,final⟩

/-- Reaching the PCS interface depends only on the arguments visible before
the call. The value returned by the opening is immaterial. -/
def Arrives (p : Reader L α D) (w : World) (xs : List Bytes) (args : ArgumentsAt α) :=
  ∃ d j d', p.init = some d ∧ p.Block w 0 d j d' xs ∧ p.atPCS d' = some args

theorem Starts.arrives (start : p.Starts m fx out view w u)
    (steps : History m fx out u f.beforePCS ts xs) (ok : f.Valid m fx b i) :
    p.Arrives w xs (argumentsAt f.pcs (view f.beforePCS)) := by
  obtain ⟨_,sem,d,init,first⟩ := start
  obtain ⟨j',d',advance,live⟩ := sem.history steps first
  exact ⟨d,j',d',init,advance,
    sem.dispatch _ _ _ ok.verify.returns.primitive_call (leaf ok.verify) _ _ live⟩

theorem Arrives.returned (start : p.Arrives w xs (argumentsAt f.pcs (view f.beforePCS)))
    (pass : o.Verified obj a w view b v k f) :
    (p.code obj a b v k n).returns w ⟨o.request,view f.beforePCS,o.bytes⟩ xs := by
  obtain ⟨_,j',d',init,advance,exit⟩ := start
  have last := advance.replay obj a b v k n (initial obj a b v k n init)
  refine ⟨d',⟨j',last.1,last.2⟩,?_⟩
  simp only [code,exit,Option.bind_some,pass.decoded]

theorem Starts.returned (start : p.Starts m fx out view w u)
    (steps : History m fx out u f.beforePCS ts xs) (ok : f.Valid m fx b i)
    (pass : o.Verified obj a w view b v k f) :
    (p.code obj a b v k n).returns w ⟨o.request,view f.beforePCS,o.bytes⟩ xs :=
  (start.arrives steps ok).returned pass

end Reader

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
