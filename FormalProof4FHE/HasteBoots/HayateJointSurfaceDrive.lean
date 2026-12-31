module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceDecoder
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadDriver

@[expose] public section
/-! Run each finite block of ordinary method instructions in the adaptive byte reader. A successful block carries the exact list of query inputs in chronological order. -/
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

structure Reader (L : ℕ) (α D : Type) where
  init : Option D
  step : HayateReaderProgram.Program (2^27+L) D
  atPCS : D → Option (ArgumentsAt α)

namespace Reader
variable (p : Reader L α D)

/-- The terminal state has the arguments for verification. Decoding cannot read
any input from the subsequent PCS execution. -/
def code (obj : Setup → Bool → Value α) (a : Setup) (b : Bool)
    (v : Version) (k n : ℕ) : Side.Front L D n where
  init := p.init
  next := p.step
  exit d := (p.atPCS d).bind (ArgumentsAt.decode obj a b v k n)

/-- A primitive may use any finite number of pure and oracle instructions. -/
inductive Block (w : World) : ℕ → D → ℕ → D → List Bytes → Prop
  | nil (j : ℕ) (d : D) : Block w j d j d []
  | cons {j l : ℕ} {d m e : D} {xs : List Bytes}
      (working : p.atPCS d = none) (success : (p.step j d).execute w = some m)
      (tail : Block w (j+1) m l e xs) :
      Block w j d l e (Driver.calls (p.step j d) ++ xs)

variable {p}

theorem Block.append (one : p.Block w j d j' d' xs) (two : p.Block w j' d' j'' d'' ys) :
    p.Block w j d j'' d'' (xs ++ ys) := by
  induction one with
  | nil => exact two
  | cons work step _ ih =>
    rw [List.append_assoc]
    exact .cons work step (ih two)

theorem Block.one (working : p.atPCS d = none) (success : (p.step j d).execute w = some d') :
    p.Block w j d (j+1) d' (Driver.calls (p.step j d)) := by
  simpa only [List.append_nil] using
    Block.cons working success (Block.nil _ _)

theorem Block.pure (working : p.atPCS d = none) (act : p.step j d = .pure (some d')) :
    p.Block w j d (j+1) d' [] := by
  have h := one (w := w) (d' := d') (j := j) working (by rw [act]; rfl)
  rw [act] at h
  exact h

variable (obj : Setup → Bool → Value α) (a : Setup) (b : Bool) (v : Version) (k n : ℕ)

def reached (p : Reader L α D) (w : World) (j : ℕ) (d : D) (xs : List Bytes) :=
  let m := machine (p.code obj a b v k n).run
  run m w p.init j = some d ∧ asked m w p.init j = xs

theorem initial (h : p.init = some d) :
    p.reached obj a b v k n w 0 d [] := ⟨h,rfl⟩

theorem advance (prior : p.reached obj a b v k n w j d xs) (working : p.atPCS d = none)
    (success : (p.step j d).execute w = some d') :
    p.reached obj a b v k n w (j+1) d' (xs ++ Driver.calls (p.step j d)) := by
  let c := p.code obj a b v k n
  have eq : atStep c.run j (run (machine c.run) w p.init j) = p.step j d := by
    rw [prior.1]
    simp only [atStep,c,Driver.Code.run,code,working,Option.bind_none,Option.isSome_none,
      Bool.false_eq_true,ite_false]
  constructor
  · rw [HayateReaderProgram.step,eq]
    exact success
  rw [asked,prior.2]
  exact congrArg (xs ++ ·) (congrArg Driver.calls eq)

theorem Block.replay (call : p.Block w j d j' d' ys)
    (prior : p.reached obj a b v k n w j d xs) :
    p.reached obj a b v k n w j' d' (xs ++ ys) := by
  induction call generalizing xs with
  | nil => simpa using prior
  | cons work step _ ih =>
    rw [← List.append_assoc]
    exact ih (advance obj a b v k n prior work step)

end Reader

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
