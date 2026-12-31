module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBulkLoads
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBulkBuffer

@[expose] public section
/-!
# Grouped-leaf entry and singleton branch
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBulkStart

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End Step Place Operand)
open HayateRustUllbcHeap (Heap Datum Address Root)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcDriver (Handler Receipt Next block invoke answer call run)
open HayateRustUllbcCall (Service Request Reply prepare)
open HayateRustUllbcExit (Dispose leave checked)
open HayateRustUllbcHashState (Bytes Output encode digest owner update Read)
open HayateRustUllbcHashCall (executed)
open HayateRustUllbcGuardTail (SafeDrop)
open HayateRustUllbcLocalLibrary (Local library local_call replay)
open HayateRustUllbcTableServices (helpers)
open HayateRustUllbcWorkerInputs (producing)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcStack (handler Imports)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcStore (write replace store load_store root_eq)
open HayateRustUllbcGroupFields (edit)
open HayateRustUllbcRvalue (step)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcResultCall (assigned)
open HayateRustUllbcRelocate (value address push map_eq)
open HayateRustUllbcMirror (enter Mirror mirror)
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcCallSites (primary)
open HayateRustUllbcFixedServices (Codec Buffers standard owned range writeBytes lengthResult)
open NativeTranscript (utf8)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k d n t u l fuel gas depth : Nat}
    {mem after post out base cur changed : Heap} {r : Next S} {s s' : S}
    {bb : BasicBlock} {inv : Invocation} {req : Request} {ans : Reply}
    {h env : Handler S} {read : Read} {p : Local} {orders : Order S} {cleanup : Dispose}
    {lib : Imports S} {eval : HayateRustUllbcTableServices.Eval}
    {ev : Option Receipt} {vs xs : List Datum} {v y : Datum} {a b : Address}
    {msg data : Bytes} {pc : Option Nat}
variable {codec full : Codec} {buf : Buffers} {len : Option Nat} {z : Output}

open HayateRustUllbcFixedCalls (site raw)
open HayateRustUllbcFixedSteps (moves)
open HayateRustUllbcParameterServices (service libraryAt)
open HayateRustUllbcParameterCalls (request response sites decl)
open HayateRustUllbcParameterSteps (Ran replied assigned_result dst next)
open HayateRustUllbcFixedVisible (Visible visible Encoded)
open HayateRustUllbcFixedFrame (Start Ready Captured ptr view zeros rootAt)
open HayateRustUllbcHashState (update_iff reset_iff effect_iff)
open HayateRustUllbcTableBorrows (reborrow)
variable {n₀ d₀ : Nat} {bytes words : Bytes}
open HayateRustUllbcParameterServices (stringValue)
open HayateRustUllbcExit (branch)
open HayateRustUllbcForwardArguments (AtCall)
open HayateRustUllbcContextFrame (afterMoves)
open HayateRustUllbcDigestReturns (relocated)
open HayateRustUllbcForwardChoice (proceed)
variable {idx size : Nat} {tree expected dg : Output}
open HayateRustUllbcExit (asserted readBits success)
open HayateRustUllbcBindFrame (equal equal_eq)
open HayateRustUllbcRootLoads (preserve less less_eq)
open HayateRustUllbcBulkServices
open HayateRustUllbcFixedServices (fixed)
open HayateRustUllbcStatic (image)
open TranscriptFrame (littleEndian)
variable {cb : Nat}
open HayateRustUllbcBulkFrame (Scalar gold Row Group method serializeWords Stored Frame Loop)
variable {x : Group} {row : Row}
open HayateRustUllbcBulkLoads (load_context load_callback load_rows load_row load_vals)
open HayateRustUllbcForwardFrames (pop_flag)

theorem first (x : Group) : Frame x base (enter method base x.args) :=
  ⟨mirror _ _ _,rfl,rfl,rfl⟩

def pre (mem : Heap) :=
  (([0,11,12,21,47,71,83,84,85,86].map Step.live ++
    [Step.assign (.slot 86 2098) (.use (.lit (.bool false) 2098) true),.live 4,.live 5,.live 6]
    ).foldlM step mem).getD mem
def borrow :=
  Step.assign (.slot 6 51694) (.ref .shared (.deref (.slot 3 82536) 111766)
    (.copy (.metadata (.slot 3 82536) 827)))

theorem length_at_start (fr : Frame x base mem)
    (ran : block h cleanup method (raw method 0) mem s = some r) :
    Frame x base r.heap ∧ r.pc = some 2 ∧ r.heap (.localSlot 5) = .bits x.rows.length := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  change (step (pre mem) (borrow) >>= some) = some cur at body
  have label : pre mem (.localSlot 3) = .pointer (x.addr) (some x.rows.length) :=
    fr.blocks
  rw [borrow,reborrow label] at body
  cases body
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  obtain ⟨pc₀,mem₀⟩ := Prod.mk.inj (Option.some.inj go)
  rw [← pc₀,← mem₀]
  refine ⟨⟨?_,fr.ctx,fr.idx,fr.blocks⟩,rfl,rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

def one (n : Nat) :=
  (HayateRustWordEval.apply (BitVec.ofNat 64 n) (BitVec.ofNat 64 1) .eq).toNat

theorem one_eq (fit : n < 2^64) :
    one n = (decide (n = 1)).toNat := by
  rw [one,HayateRustWordEval.apply,HayateRustWordEval.flag_eq]
  have iff : BitVec.ofNat 64 n = 1#64 ↔ n = 1 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
    rfl
  exact congrArg Bool.toNat (Bool.eq_iff_iff.mpr (by rw [beq_iff_eq,iff,decide_eq_true_iff]))

theorem choose (ok : Stored x cb base) (fr : Frame x base mem)
    (len₀ : mem (.localSlot 5) = .bits x.rows.length)
    (ran : block h cleanup method (raw method 2) mem s = some r) :
    Frame x base r.heap ∧ ((r.pc = some 3 ∧ x.rows.length = 1) ∨
      (r.pc = some 4 ∧ x.rows.length ≠ 1)) := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  rw [← overwrite len₀] at body
  cases body
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  have term : (raw method 2).exit = .bool (.move (.slot 4 2098)) 3 4 := rfl
  rw [term] at go
  rcases branch go with ⟨got,pos⟩|⟨got,pos⟩
  · have bit : one x.rows.length = 0 := (Prod.mk.inj (Option.some.inj got)).1
    rw [one_eq ok.fits] at bit
    refine ⟨?_,.inr ⟨pos,by simpa using bit⟩⟩
    rw [pop_flag got]
    refine ⟨?_,fr.ctx,fr.idx,fr.blocks⟩
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl
  have bit : one x.rows.length = 1 := (Prod.mk.inj (Option.some.inj got)).1
  rw [one_eq ok.fits] at bit
  refine ⟨?_,.inl ⟨pos,by simpa using bit⟩⟩
  rw [pop_flag got]
  refine ⟨?_,fr.ctx,fr.idx,fr.blocks⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBulkStart
