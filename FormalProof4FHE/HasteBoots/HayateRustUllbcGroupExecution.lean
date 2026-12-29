module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGroupRoute

@[expose] public section
/-!
# Recover the two child executions from a single successful Rust table worker
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGroupExecution

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End Step Operand Place)
open HayateRustUllbcHeap (Datum Heap Root Address)
open HayateRustUllbcRvalue (step assign evaluate)
open HayateRustUllbcSlotEffects (intact arguments moved body exit)
open HayateRustUllbcReadOnlyCalls (Quiet keeps)
open HayateRustUllbcGuards (separate avoids follow need)
open HayateRustUllbcSeparate (writing taking)
open HayateRustUllbcLength (targets destination)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcGuardTail (SafeDrop dropped later)
open HayateRustUllbcHashState (Output digest Read service Bytes)
open HayateRustUllbcCall (Reply Request prepare prepared)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcDriver (Handler Receipt call invoke block run Next)
open HayateRustUllbcStack (Frame Imports Child handler children)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcTableServices (Eval helpers)
open HayateRustUllbcReplay (Good completed)
open HayateRustUllbcResultCall (assigned)
open HayateRustUllbcStackReturn (at_site Returned)
open HayateRustUllbcGuardMoves (original transferred)
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcMove (take takeAll)
open HayateRustUllbcDigestReturns (Produced library)
open HayateRustUllbcStore (replace root_eq write)
open HayateRustUllbcVectorSites (raw)
open HayateRustUllbcCallSites (primary)
open HayateRustReturnValues (target)
open HayateRustUllbcGroupSlice (firstBlock flag flag_lt)
open HayateRustUllbcRelocate (value push address map_eq)
open HayateRustUllbcMirror (enter mirror Mirror)
open HayateRustUllbcLeafSlots (result vector each)
open HayateRustUllbcBranchReads (read_slot)
open HayateRustUllbcExit (asserted)
open HayateRustUllbcRvalue (borrow)
open HayateRustUllbcCallbackChild (forwarded)
open HayateRustUllbcCallbackFrame (twice)
open HayateRustUllbcGroupLayout
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcGroupFields
open HayateRustUllbcTableBorrows (reborrow)
open HayateRustUllbcGroupFirst (measured)
open HayateRustUllbcGroupSelect
open HayateRustUllbcGroupMembers (borrowed withMembers)
open HayateRustUllbcGroupMembers (asking)
open HayateRustUllbcGroupLeafArgs
open HayateRustUllbcExit (success)
open HayateRustUllbcLeafSlots (handlerFor)
open HayateRustUllbcGroupHashed
open HayateRustUllbcGroupUnwrap (continued branched switched extracted)
open HayateRustUllbcGroupLayout.Layout (digests)
open HayateRustUllbcGroupDigests (sliced sliced_image collected)
open HayateRustUllbcGroupPathBound (validated image checked)
open HayateRustUllbcGroupPathArgs
open HayateRustUllbcPathResult (unchanged)
open HayateRustUllbcExit (drop)
open HayateRustUllbcGroupVote (checked_path accepted_path dropping stopped)
open HayateRustUllbcGroupPathBound (in_range)
open HayateRustUllbcGuardRun (continuation)
open HayateRustUllbcWorkerInputs (producing)
open HayateRustUllbcWorkerLibrary (scheduled)
open HayateRustUllbcLocalLibrary (restrict)
open HayateRustUllbcGroupRoute
open HayateRustUllbcParallel (accepted)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k n d u fuel depth gas : Nat} {bb : BasicBlock} {inv : Invocation}
    {s t : S} {mem post after out : Heap} {r : Next S} {pc : Option Nat}
    {a : Reply} {ev : Option Receipt} {xs : List Datum}
    {lib : Imports S} {cleanup : Dispose} {h env : Handler S} {p : Local}
    {orders : Order S} {child : Child S} {read : Read} {e : End} {v : Datum} {z : Output}
variable {eval : Eval} {req : Request} {cur : Heap}
variable {ds : List Output} {msg : Bytes}
variable {addr : Address} {cap len : Nat}
variable {base prior : Heap} {index : Nat}
variable {l : Layout} {changes : List (Nat × Datum)}
    {ty src dst dest arg f q field inner : Nat} {mode : Bool}
variable {members : List Datum} {ans : Reply} {final changed : Heap}
variable {w : Witness}
theorem trace (safe : SafeDrop cleanup) (quiet : Quiet eval) (loaded : l.Loaded base)
    (ran : Exec eval p orders read env cleanup fuel depth gas (some 0)
      (enter worker base (l.args k)) s = some (post,t))
    (good : Good worker none post) :
    ∃ ms ds, let w := Witness.mk base l k ms ds
      w.Fits read ∧ Frames (library (helpers eval p) orders read env) cleanup fuel depth s w ∧
      Follows (handlerFor eval p orders read env cleanup fuel depth) cleanup w
        (some 0) (enter worker base (l.args k)) s := by
  have pos0 : source worker 0 = some firstBlock := rfl
  obtain ⟨_,r0,run0,_,tail0⟩ := step_at pos0 ran
  obtain ⟨go0,ctx2,ix,groups,ltg⟩ := measured (initial loaded) run0
  rw [go0] at tail0
  have pos2 : source worker 2 = some select := rfl
  obtain ⟨_,r2,run2,_,tail2⟩ := step_at pos2 tail0
  obtain ⟨go2,ms,sel⟩ := selection ctx2 ix run2
  rw [go2] at tail2
  have pos4 : source worker 4 = some hashes := rfl
  obtain ⟨_,r4,run4,state4,tail4⟩ := step_at pos4 tail2
  obtain ⟨go4,ds,after4,rec4,im4,len,seen,⟨n4,post4,lower4,leaves⟩,ctx6,h15⟩ :=
    hashed safe quiet sel run4 (later_step safe tail4 good)
  rw [state4] at leaves
  rw [go4] at tail4
  have pos6 : source worker 6 = some branch := rfl
  obtain ⟨_,r6,run6,_,tail6⟩ := step_at pos6 tail4
  obtain ⟨go6,ctx8,h14⟩ := branched ctx6 h15 run6
  rw [go6] at tail6
  have pos8 : source worker 8 = some switch := rfl
  obtain ⟨_,r8,run8,_,tail8⟩ := step_at pos8 tail6
  obtain ⟨go8,ctx9,h14'⟩ := switched ctx8 h14 run8
  rw [go8] at tail8
  have pos9 : source worker 9 = some payload := rfl
  obtain ⟨_,r9,run9,_,tail9⟩ := step_at pos9 tail8
  obtain ⟨go9,ctx12,h13⟩ := extracted ctx9 h14' run9
  rw [go9] at tail9
  have pos12 : source worker 12 = some collect := rfl
  obtain ⟨_,r12,run12,_,tail12⟩ := step_at pos12 tail9
  obtain ⟨go12,stores,_⟩ := collected ctx12 h13 run12
  rw [go12] at tail12
  have pos16 : source worker 16 = some bound := rfl
  obtain ⟨_,r16,run16,_,tail16⟩ := step_at pos16 tail12
  have test := run16
  rw [stores] at test
  obtain ⟨go16,copy,ltp⟩ := checked loaded ctx12.image test
  have paths : r16.heap (.localSlot 41) = .bits l.np := by rw [copy]; rfl
  rw [go16] at tail16
  have pos19 : source worker 19 = some checkPath := rfl
  obtain ⟨_,r19,run19,state19,tail19⟩ := step_at pos19 tail16
  have path := run19
  rw [copy] at path
  obtain ⟨go19,vote,rec19,n19,post19,lower19,checked₀⟩ :=
    checked_path loaded ctx12.image path (later_step safe tail19 good)
  rw [state19] at checked₀
  have stable := outside ctx12.image l k ds
  have original := original_vector r9.heap l k ds
  rw [go19] at tail19
  have pos21 : source worker 21 = some testPath := rfl
  obtain ⟨_,r21,run21,_,tail21⟩ := step_at pos21 tail19
  have go21 := accepted_path vote run21
  rw [go21] at tail21
  have pos22 : source worker 22 = some finish := rfl
  obtain ⟨_,r22,run22,_,tail22⟩ := step_at pos22 tail21
  have go22 := dropping run22
  rw [go22] at tail22
  have pos24 : source worker 24 = some done := rfl
  obtain ⟨_,r24,run24,_,_⟩ := step_at pos24 tail22
  have go24 := stopped run24
  refine ⟨ms,ds,⟨loaded,sel.get,sel.len,ltg,ltp,len,seen⟩,?_,?_⟩
  · exact ⟨⟨n4,post4,_,lower4,im4,leaves⟩,⟨n19,post19,_,lower19,stable,original,checked₀⟩⟩
  refine link pos0 (by decide +kernel) run0 go0 groups ?_
  refine link pos2 (by decide +kernel) run2 go2 True.intro ?_
  refine link pos4 (by decide +kernel) run4 go4 ⟨_,im4,rec4⟩ ?_
  refine link pos6 (by decide +kernel) run6 go6 True.intro ?_
  refine link pos8 (by decide +kernel) run8 go8 h14 ?_
  refine link pos9 (by decide +kernel) run9 go9 h14' ?_
  refine link pos12 (by decide +kernel) run12 go12 True.intro ?_
  refine link pos16 (by decide +kernel) run16 go16 paths ?_
  refine link pos19 (by decide +kernel) run19 go19 ⟨_,stable,original,rec19⟩ ?_
  refine link pos21 (by decide +kernel) run21 go21 vote ?_
  refine link pos22 (by decide +kernel) run22 go22 True.intro ?_
  refine link pos24 (by decide +kernel) run24 go24 True.intro ?_
  exact .stop
theorem accepted_worker (safe : SafeDrop cleanup) (quiet : Quiet eval)
    (loaded : l.Loaded base)
    (frame : Frame (library (helpers eval p) orders read env) cleanup fuel depth
      worker s base (l.args k) post accepted t) :
    t = s ∧ ∃ ms ds, let w := Witness.mk base l k ms ds
      w.Fits read ∧ Frames (library (helpers eval p) orders read env) cleanup fuel depth s w ∧
      Follows (handlerFor eval p orders read env cleanup fuel depth) cleanup w
        (some 0) (enter worker base (l.args k)) s := by
  have good := (HayateRustUllbcStackReturn.good_iff frame).mpr (fun _ => rfl)
  exact ⟨HayateRustUllbcDigestReceiver.receiver (by decide +kernel) frame,
    trace safe quiet loaded frame.executed good⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGroupExecution
