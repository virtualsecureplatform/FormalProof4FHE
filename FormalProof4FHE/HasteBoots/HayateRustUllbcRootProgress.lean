module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRootStage

@[expose] public section
/-!
# Every executed basic block preserves the root-scan invariant
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRootProgress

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
open HayateRustUllbcRootFrame (method commitment Batch element acc result Stored Frame Cursor Active)
open HayateRustUllbcExit (asserted readBits success)
open HayateRustUllbcBindFrame (equal equal_eq)
variable {x : Batch}
open HayateRustUllbcRootLoads (load_root load_tree load_index load_count load_context preserve less lower upper)
open HayateRustUllbcForwardFrames (pop_flag)
open HayateRustUllbcRootSelect (treePtr Pick Choice)
open HayateRustUllbcRootIndex (Index Count)

open HayateRustUllbcRootChild (Called child)
open HayateRustUllbcRootMoves (values)
open HayateRustUllbcRootBound (Bound Checked)
open HayateRustUllbcRootCompare (Compared)
open HayateRustUllbcRootPush (Added)
open HayateRustUllbcRootTest (Test)
open HayateRustUllbcRootRows (Compute Inputs Row Prefix extend binder Binders step_row)
variable {f : Compute}
open HayateRustUllbcRootStage (At nextIndex Reached)
theorem progress (safe : SafeDrop cleanup) (ok : Stored x base)
    (bind : Binders (libraryAt codec full eval p orders read env) cleanup fuel x base f)
    (stage : Reached x f base mem n (some j))
    (ran : Ran codec full eval p orders read env cleanup fuel depth method j mem s r) :
    Reached x f base r.heap (nextIndex j n) r.pc := by
  obtain ⟨pre,at₀⟩ := stage
  cases at₀ with
  | begin₀ fr zero =>
    obtain ⟨frame,pc,len⟩ := HayateRustUllbcRootStart.length_at_start fr ran
    rw [pc]
    exact ⟨pre,.alloc frame zero len⟩
  | alloc fr zero len =>
    obtain ⟨frame,pc,empty⟩ := HayateRustUllbcRootStart.capacity ok fr len ran
    rw [pc]
    exact ⟨pre,.init frame zero empty⟩
  | init fr zero empty =>
    obtain ⟨frame,pc⟩ := HayateRustUllbcRootStart.start fr empty ran
    rw [pc]
    subst n
    exact ⟨pre,.head frame⟩
  | head fr =>
    obtain ⟨frame,pc⟩ := HayateRustUllbcRootTest.measured fr ran
    rw [pc]
    exact ⟨pre,.test frame⟩
  | test fr =>
    rcases HayateRustUllbcRootTest.test ok fr ran with ⟨pc,act⟩|⟨pc,eq,fin⟩
    · rw [pc]
      exact ⟨pre,.active act⟩
    rw [pc]
    exact ⟨pre,.exit fin eq⟩
  | active fr =>
    obtain ⟨frame,pc⟩ := HayateRustUllbcRootSelect.check_tree ok fr ran
    rw [pc]
    exact ⟨pre,.pick frame⟩
  | exit fr eq =>
    subst n
    obtain ⟨pc,ret⟩ := HayateRustUllbcRootTest.finish fr ran
    rw [pc]
    exact ⟨pre,.returned rfl ret⟩
  | pick fr =>
    obtain ⟨frame,pc⟩ := HayateRustUllbcRootSelect.choose fr ran
    rw [pc]
    cases mode : x.lift with
    | true => exact ⟨pre,.liftChoice mode frame⟩
    | false => exact ⟨pre,.plainChoice mode frame⟩
  | liftChoice mode fr =>
    obtain ⟨frame,pc⟩ := HayateRustUllbcRootIndex.lift_index ok fr ran
    rw [pc]
    exact ⟨pre,.liftIndex mode frame⟩
  | liftIndex mode fr =>
    obtain ⟨⟨_,frame⟩,pc⟩ := HayateRustUllbcRootCount.lift_count ok fr ran
    rw [pc]
    exact ⟨pre,.liftCount mode frame⟩
  | liftCount mode fr =>
    obtain ⟨call,pc⟩ := HayateRustUllbcRootBound.lift ran
    obtain ⟨z,row,frame⟩ := step_row bind fr (j := 17) (r := r) (depth := depth) (s := s)
      (by rw [binder,mode]; exact call) (fun got hit => HayateRustUllbcRootMoves.lift ok fr got hit)
    rw [pc]
    exact ⟨pre,.liftDone row frame⟩
  | liftDone row fr =>
    obtain ⟨frame,pc⟩ := HayateRustUllbcRootBound.lift_done fr ran
    rw [pc]
    exact ⟨pre,.bound row frame⟩
  | plainChoice mode fr =>
    obtain ⟨frame,pc⟩ := HayateRustUllbcRootIndex.plain_index ok fr ran
    rw [pc]
    exact ⟨pre,.plainIndex mode frame⟩
  | plainIndex mode fr =>
    obtain ⟨⟨_,frame⟩,pc⟩ := HayateRustUllbcRootCount.plain_count ok fr ran
    rw [pc]
    exact ⟨pre,.plainCount mode frame⟩
  | plainCount mode fr =>
    obtain ⟨call,pc⟩ := HayateRustUllbcRootBound.plain ran
    obtain ⟨z,row,frame⟩ := step_row bind fr (j := 18) (r := r) (depth := depth) (s := s)
      (by rw [binder,mode]; exact call) (fun got hit => HayateRustUllbcRootMoves.plain ok fr got hit)
    rw [pc]
    exact ⟨pre,.plainDone row frame⟩
  | plainDone row fr =>
    obtain ⟨frame,pc⟩ := HayateRustUllbcRootBound.plain_done fr ran
    rw [pc]
    exact ⟨pre,.bound row frame⟩
  | bound row fr =>
    obtain ⟨frame,pc⟩ := HayateRustUllbcRootBound.check_commitment fr ran
    rw [pc]
    exact ⟨pre,.checked row frame⟩
  | checked row fr =>
    obtain ⟨z,got⟩ : ∃ z, x.cs[n]? = some z := ⟨_,List.getElem?_eq_getElem fr.live⟩
    obtain ⟨frame,pc⟩ := HayateRustUllbcRootCompare.compare ok fr got ran
    rw [pc]
    exact ⟨pre,.compared row got frame⟩
  | compared row got fr =>
    rcases HayateRustUllbcRootCompare.choose fr ran with ⟨pc,rfl,frame,root⟩|⟨pc,_⟩
    · rw [pc]
      exact ⟨pre,.accepted row got frame root⟩
    rw [pc]
    exact ⟨pre,.fail⟩
  | accepted row got fr root =>
    obtain ⟨frame,pc⟩ := HayateRustUllbcRootPush.append ok fr got root ran
    rw [pc]
    exact ⟨pre,.added row got frame⟩
  | added row got fr =>
    obtain ⟨frame,pc⟩ := HayateRustUllbcRootNext.advance ok fr ran
    rw [pc]
    exact ⟨extend pre got row,.head frame⟩
  | fail =>
    obtain ⟨pc,bad⟩ := HayateRustUllbcRootError.reject safe ran
    rw [pc]
    exact ⟨pre,.dropped bad⟩
  | dropped bad =>
    obtain ⟨pc,reject⟩ := HayateRustUllbcRootError.rejected bad ran
    rw [pc]
    exact ⟨pre,.rejected reject⟩

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRootProgress
