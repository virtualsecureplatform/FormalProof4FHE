module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceOperands
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceOperations
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadCombine

@[expose] public section
/-! At the instant of a PCS invocation, only the parameters, commitments, stage data, layout option, submitted proof and receiver are available to the reader. Decode these inputs before computing any PCS result. -/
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

structure ArgumentsAt (α : Type) where
  ps : Value α
  roots : Value α
  stages : Value α
  layouts : Value α
  proof : Value α
  receiver : HayateFlow.Cursor

def argumentsAt (c : Call α) (receiver : HayateFlow.Cursor) : ArgumentsAt α :=
  ⟨c.arg 0,c.arg 2,c.arg 3,c.arg 4,c.arg 5,receiver⟩

theorem Operand.congr {c' : Call α} {cursor' : HayateFlow.Cursor}
    (eq : argumentsAt c cursor = argumentsAt c' cursor')
    (h : Operand obj a b v k c cursor q pf) : Operand obj a b v k c' cursor' q pf := by
  simp only [argumentsAt,ArgumentsAt.mk.injEq] at eq
  obtain ⟨p,r,s,l,f,rfl⟩ := eq
  obtain ⟨args,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h
  refine ⟨?_,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
  obtain ⟨sc,code,ctx,reg,role,rs,st,ls,pr,cap⟩ := args
  constructor
  all_goals
    simp only [← p,← r,← s,← l,← f]
    assumption

namespace ArgumentsAt

def encoding (obj : Setup → Bool → Value α) (a : Setup)
    (b : Bool) (v : Version) (k : ℕ) (regs : ArgumentsAt α)
    (q : ByteOracle.Xof.Deferred.Request n) (pf : Vectors.Proof) :=
  ∃ c, argumentsAt c regs.receiver = regs ∧ Operand obj a b v k c regs.receiver q pf

def decode (obj : Setup → Bool → Value α) (a : Setup)
    (b : Bool) (v : Version) (k n : ℕ) (regs : ArgumentsAt α) : Option (Side.Start n) :=
  if h : ∃ q : ByteOracle.Xof.Deferred.Request n, ∃ pf, encoding obj a b v k regs q pf then
    some ⟨h.choose,regs.receiver,Vectors.codec.encode h.choose_spec.choose⟩
  else none

theorem decode_eq (h : Operand obj a b v k c cursor q pf) :
    decode obj a b v k n (argumentsAt c cursor) =
      some ⟨q,cursor,Vectors.codec.encode pf⟩ := by
  have e : ∃ d : ByteOracle.Xof.Deferred.Request n, ∃ proof,
      encoding obj a b v k (argumentsAt c cursor) d proof := ⟨q,pf,c,rfl,h⟩
  obtain ⟨d,eq,got⟩ := e.choose_spec.choose_spec
  obtain ⟨same,read⟩ := (got.congr eq).unique h
  rw [decode,dite_eq_left e,read,same]
  rfl

theorem none_iff {regs : ArgumentsAt α} :
    decode obj a b v k n regs = none ↔
      ∀ q : ByteOracle.Xof.Deferred.Request n, ∀ pf, ¬ encoding obj a b v k regs q pf := by
  unfold decode
  split
  next yes =>
    simp only [reduceCtorEq,false_iff]
    exact fun h => h _ _ yes.choose_spec.choose_spec
  next no => exact ⟨fun _ q pf h => no ⟨q,pf,h⟩,fun _ => rfl⟩

end ArgumentsAt

theorem Opening.Verified.decoded (h : o.Verified obj a w view b v k f) :
    ArgumentsAt.decode obj a b v k n (argumentsAt f.pcs (view f.beforePCS)) =
      some ⟨o.request,view f.beforePCS,o.bytes⟩ :=
  ArgumentsAt.decode_eq h.operand

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
