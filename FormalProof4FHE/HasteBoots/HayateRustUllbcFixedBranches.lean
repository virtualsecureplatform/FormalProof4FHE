module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcFixedTags

@[expose] public section
/-!
# Relate the two returned tags and the projected Rust switch operand
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcFixedBranches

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
open HayateRustUllbcFixedServices
open HayateRustUllbcFixedCalls (raw site calls request response answering)
open HayateRustUllbcFixedSteps (next dst Ran shape called moves)
open HayateRustUllbcEffects (Path Change follow destination)
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcFixedVisible (Visible Encoded visible live_value)
open HayateRustUllbcEffects (local_unchanged)
open HayateRustUllbcFixedDrops (Owned result_owned vector_owned)
open HayateRustUllbcHashState (history_iff message_iff update_iff reset_iff effect_iff)
open HayateRustUllbcTableBorrows (reborrow)
open HayateRustUllbcFixedFrame (Frame Captured Ready Start Retry Written ptr view zeros rootAt)
open HayateRustUllbcFixedResponses (replied assigned_result plain enabled Recorded marked Advanced afterMoves)
open HayateRustUllbcFixedBorrows (stack_moves vec_moves fast slow cleared)
open HayateRustUllbcLength (targets destination)
open HayateRustUllbcPhases (instructions phases Phase)
open HayateRustUllbcTableState (noTrailer)
open HayateRustReturnValues (target)
open HayateRustMir (SiteRef Instruction Poll Register Rhs)
open HayateRustUllbcForwardSites (emit)

open HayateRustUllbcEval (tagOrBits)
open HayateRustUllbcCapture (collect capture captured Segment Write)
open HayateRustUllbcBlock (beforeExit tick)
open HayateRustUllbcBranchReads (Agrees)
open HayateRustUllbcSchedule (clear)
open HayateRustUllbcFixedSites
open HayateRustUllbcFixedControl (instruction observed_at checks)
open HayateRustUllbcLeafTests (matches_slot)
open HayateRustUllbcFixedTags (same_block written_at post_call unwrap_tag)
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
variable {codec : Codec} {buf : Buffers} {len : Option Nat}
variable {used : Nat} {reply : Reply} {cap : Nat} {xs₀ : List Datum}
variable {changes : List Change} {path : Path} {root : Root} {form : HayateRustUllbc.Field}
variable {n₀ d₀ : Nat} {bytes words : Bytes} {z : Output}
variable {ph : Phase} {ref job : SiteRef} {op : Instruction} {how : Poll} {fn : String}
    {rhs : Rhs} {svc svc₀ : Service} {seg : Segment} {writes : List Write}
    {reg tags : Register} {e : End}
theorem six (frame : Frame base a buf read (some 8) mem) :
    ∃ len, mem (.localSlot 6) = lengthResult len := by
  cases frame with
  | branch h => exact ⟨_,h.six⟩

theorem vector (frame : Frame base a buf read (some 16) mem) :
    tagOrBits (mem (.localSlot 23)) = some 0 := by
  cases frame with
  | unwrap _ _ res => rw [res]; rfl

theorem stack_tag (frame : Frame base a buf read (some 8) mem) :
    ∃ n, tagOrBits (mem (.localSlot 6)) = some n := by
  obtain ⟨len,eq⟩ := six frame
  rw [eq]
  cases len
  · exact ⟨1,rfl⟩
  · exact ⟨0,rfl⟩

theorem passed (sel : Selected i) (hit : source i bb.number = some bb)
    (ran : block h cleanup i bb mem s = some r) :
    (bb.number = 7 → r.pc = some 8) ∧ (bb.number = 13 → r.pc = some 16) := by
  obtain ⟨_,_,_,_,go⟩ := completed ran
  constructor <;> intro loc <;> rw [same_block hit loc] at go <;>
    rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (Prod.mk.inj (Option.some.inj go)).1.symm

theorem landing (sel : Selected i) (hit : source i bb.number = some bb)
    (ran : block h cleanup i bb mem s = some r)
    (frame : Frame base a buf read r.pc r.heap) :
    (bb.number = 7 → ∃ n, tagOrBits (r.heap (.localSlot 6)) = some n) ∧
    (bb.number = 13 → tagOrBits (r.heap (.localSlot 23)) = some 0) := by
  obtain ⟨a,b⟩ := passed sel hit ran
  exact ⟨fun e => stack_tag (a e ▸ frame),fun e => vector (b e ▸ frame)⟩
theorem copied (sel : Selected i) (eq : mem (.localSlot 6) = lengthResult len)
    (col : collect svc (phases i (raw i 8)) mem = some (writes,out)) :
    (beforeExit i (raw i 8) out (.localSlot 12)) =
      .bits (if len.isSome then 0 else 1) := by
  rw [← overwrite eq] at col
  cases len <;> rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases col <;> rfl

theorem branch (sel : Selected i) (hit : source i bb.number = some bb)
    (frame : Frame base a buf read (some bb.number) mem)
    (cap : capture svc cleanup i bb mem = some seg)
    (guard : Guard mem post reg bb.number (instructions i bb).length) :
    Agrees i (beforeExit i bb seg.last) reg reg bb.exit := by
  rcases (checks sel (source_mem hit)).2.1 with here | other
  · rw [here] at frame
    obtain ⟨len,slot⟩ := six frame
    have col := (captured cap).1
    rw [here,same_block hit here] at guard
    rw [same_block hit here] at col ⊢
    have eq : tagOrBits (mem (.localSlot 6)) = some (reg 12) := by
      rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact guard
    have tag : reg 12 = if len.isSome then 0 else 1 := by
      rw [slot] at eq
      cases len <;> exact (Option.some.inj eq).symm
    have ok := matches_slot (copied sel slot col) tag
    rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ok
  generalize endEq : bb.exit = term at other ⊢
  cases term <;> try first | trivial | contradiction
  intro bad
  rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcFixedBranches
