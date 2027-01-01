module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceObserver

@[expose] public section
/-! Derive the projected caller's log and trace rules from individual instrumented operations. -/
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
open HayateRustCausal (Language Causal)
open Observations (Action Answer Captured closing)
open HayateFlow (Cursor)
variable {q : Application α k} {vm : Machine α S} {y : Cursor} {log : Observations.Record α}
open Submission (full full_limit)
open Notice (RoleReader)
variable {n : ℕ} {f : Span α S} {o : Opening n}
    {goal : Circuit.Statement k → Prop} {task : Circuit.Replay.Spec (Vectors.index b) k goal}
variable {env : Interface α S} {vms : World → Machine α S}
open MachineCode.Erasure (Base State project watch written after Tape)
open HayateRustFrames (misses)
open NativeBatch (parentLabel)
namespace Logged

variable {T : Type} {x y' : State α T} {target : Base T} {ops : Emission α (Base T)}
    {name : String} {start stop : Cursor}

/-- An ordinary successful transcript operation. Both the field stream
and the receipt for its consumed bytes are counted. -/
structure Sent (w : World) (start : Cursor) (ts : List Token)
    (stop : Cursor) (xs : List Bytes) : Prop where
  trace : HayateRustTokens.Trace w start ts stop xs
  clear : ∀ t ∈ ts, misses parentLabel t
  ordinary : ∀ t ∈ ts, Draws.ordinary t
  sized : ∀ q ∈ xs, Slice q

theorem Sent.nil (c : Cursor) : Sent w c [] c [] :=
  ⟨.nil c,by simp,by simp,by simp⟩

theorem Sent.append {mid : Cursor} (p : Sent w start ts mid xs) (q : Sent w mid us stop ys) :
    Sent w start (ts ++ us) stop (xs ++ ys) :=
  ⟨p.trace.append q.trace,
    fun t h => (List.mem_append.mp h).elim (p.clear t) (q.clear t),
    fun t h => (List.mem_append.mp h).elim (p.ordinary t) (q.ordinary t),
    fun x h => (List.mem_append.mp h).elim (p.sized x) (q.sized x)⟩

def recorded (ops : Emission α (Base T)) (w : World) : Emission α (State α T) :=
  fun name c x y ts xs =>
    ops name c (project x) (project y) ts xs ∧ Sent w x.1 ts y.1 xs ∧
      watch y = (watch x).issue xs ∧ written y = (written x).issue ts

def effects (obj : Setup → Bool → Value α) (a : Setup) (w : World)
    (ops : Emission α (Base T)) : Effects α (State α T) where
  region _ _ _ _ _ := True
  leaf name c x y :=
    if name = verifyProjected then
      (∃ n, ∃ o : Opening n, o.Returned obj a w Prod.fst c x y ∧ o.Sized a w) ∧
        watch y = (watch x).enter (argumentsAt c x.1) ∧ written y = (written x).enter
    else
      (∃ ts xs, recorded ops w name c x y ts xs) ∧
        (name = "mir::return" → watch y = watch x ∧ written y = written x)

theorem interprets :
    Interprets m (effects obj a w ops) (recorded ops w) Prod.fst w := by
  constructor
  · intro name c x y ne _ h
    simp only [effects,ite_eq_right ne] at h
    exact h.1
  exact fun _ _ _ _ _ _ _ _ _ sent => ⟨sent.2.1.trace,sent.2.1.clear⟩

theorem released : Draws.Released m (effects obj a w ops) (recorded ops w) :=
  fun _ _ _ _ _ _ _ _ _ sent => sent.2.1.ordinary

theorem slices : Slices m (effects obj a w ops) (recorded ops w) :=
  fun _ _ _ _ _ _ _ _ _ sent => sent.2.1.sized

theorem sizedPort : SizedPort obj a w Prod.fst m (effects obj a w ops) := by
  intro c x y _ h
  simp only [effects,↓reduceIte] at h
  exact h.1

theorem tracked :
    CallLog.Tracked watch Prod.fst m (effects obj a w ops) (recorded ops w) := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ sent => sent.2.2.1,?_,?_⟩
  · intro c x y _ h
    simp only [effects,↓reduceIte] at h
    exact h.2.1
  intro c x y h
  simp only [effects] at h
  exact (h.2 trivial).1

theorem ordinary (ne : name ≠ verifyProjected) (step : ops name c (project x) target ts xs)
    (send : Sent w x.1 ts target.1 xs) (ret : name = "mir::return" → xs = [] ∧ ts = []) :
    (effects obj a w ops).leaf name c x (after x target (.ordinary xs ts)) := by
  simp only [effects,ite_eq_right ne]
  refine ⟨⟨ts,xs,step,send,rfl,rfl⟩,?_⟩
  intro h
  change (watch x).issue xs = _ ∧ (written x).issue ts = _
  rw [(ret h).1,(ret h).2]
  simp [CallLog.issue,Tape.issue]

theorem silent (ne : name ≠ verifyProjected) (step : ops name c (project x) target [] [])
    (same : x.1 = target.1) :
    (effects obj a w ops).leaf name c x (after x target (.ordinary [] [])) :=
  ordinary ne step (same ▸ Sent.nil _) (fun _ => ⟨rfl,rfl⟩)

theorem returned (step : ops "mir::return" c (project x) (project x) [] []) :
    (effects obj a w ops).leaf "mir::return" c x x := by
  simp only [effects]
  exact ⟨⟨[],[],step,Sent.nil _,by simp [CallLog.issue,Tape.issue]⟩,fun _ => ⟨trivial,trivial⟩⟩

theorem opening (call : o.Returned obj a w Prod.fst c (project x) target) (size : o.Sized a w) :
    (effects obj a w ops).leaf verifyProjected c x (after x target (.opening c)) := by
  simp only [effects,↓reduceIte]
  exact ⟨⟨n,o,⟨call.args,call.raw,call.start,call.done,call.room,call.stop⟩,size⟩,rfl,rfl⟩

end Logged

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
