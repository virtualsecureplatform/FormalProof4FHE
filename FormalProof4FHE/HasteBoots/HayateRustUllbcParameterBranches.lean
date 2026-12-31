module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcParameterTags

@[expose] public section
/-!
# Derive the bincode success branch from the raw discriminant
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcParameterBranches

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
open HayateRustUllbcFixedSites (Stage Watch passing external)
variable {reg : Register} {ref : SiteRef} {op : Instruction} {ph : Phase}
open HayateRustUllbcParameterSites
open HayateRustUllbcParameterControl (checks instruction observed_at)
open HayateRustUllbcFixedTags (same_block)
open HayateRustUllbcLeafTests (matches_slot)
variable {svc : Service} {writes : List Write} {seg : Segment} {rhs : Rhs}
open HayateRustUllbcParameterFrame (Input Frame slot Recorded marked Advanced)

theorem four (frame : Frame 142 base a buf msg read (some 7) mem) :
    ∃ len, mem (.localSlot 4) = lengthResult len := by
  change HayateRustUllbcPlainFrame.Frame base a buf read (some 7) mem at frame
  cases frame with
  | branch h => exact ⟨_,h.four⟩

theorem landing (sel : Selected i) (hit : source i bb.number = some bb)
    (ran : block h cleanup i bb mem s = some r)
    (frame : Frame i base a buf msg read r.pc r.heap)
    (yes : resultTag i bb.number k = true) :
    ∃ n, tagOrBits (r.heap (.localSlot (if i = 142 ∧ bb.number = 4 then 4 else resultSlot i))) =
      some n ∧ (unwrapSite i (next i bb.number) = true → n = 0) := by
  obtain ⟨_,_,_,_,go⟩ := completed ran
  rcases HayateRustUllbcParameterTags.tag_at sel yes with
      ⟨rfl,x,rfl⟩|⟨rfl,x,rfl⟩|⟨rfl,x,rfl⟩ <;> rw [same_block hit x] at go <;>
    rw [x] <;> rw [← (Prod.mk.inj (Option.some.inj go)).1] at frame
  · obtain ⟨len,eq⟩ := four frame
    change ∃ n, tagOrBits (r.heap (.localSlot 4)) = some n ∧ (false = true → n = 0)
    rw [eq]
    cases len
    · exact ⟨1,rfl,by intro h; contradiction⟩
    exact ⟨0,rfl,by intro h; contradiction⟩
  · change HayateRustUllbcPlainFrame.Frame base a buf read (some 17) r.heap at frame
    cases frame with
    | unwrap _ _ res =>
      refine ⟨0,?_,fun _ => rfl⟩
      change tagOrBits (r.heap (.localSlot 21)) = some 0
      rw [res]
      rfl
  change HayateRustUllbcMatrixFrame.Frame base a msg read (some 6) r.heap at frame
  cases frame with
  | encoded res =>
    refine ⟨0,?_,fun _ => rfl⟩
    change tagOrBits (r.heap (.localSlot 3)) = some 0
    rw [res]
    rfl

theorem copied (eq : mem (.localSlot 4) = lengthResult len)
    (col : collect svc (phases 142 (raw 142 7)) mem = some (writes,out)) :
    beforeExit 142 (raw 142 7) out (.localSlot 10) =
      .bits (if len.isSome then 0 else 1) := by
  rw [← overwrite eq] at col
  cases len <;> cases col <;> rfl

theorem branch (sel : Selected i) (hit : source i bb.number = some bb)
    (frame : Frame i base a buf msg read (some bb.number) mem)
    (cap : capture svc cleanup i bb mem = some seg)
    (guard : Guard i mem post reg bb.number (instructions i bb).length) :
    Agrees i (beforeExit i bb seg.last) reg reg bb.exit := by
  rcases (checks sel (source_mem hit)).2.1 with here | other
  · rcases cases_of sel with rfl|rfl
    · rw [here] at frame
      obtain ⟨len,slot₀⟩ := four frame
      have col := (captured cap).1
      rw [here,same_block hit here] at guard
      rw [same_block hit here] at col ⊢
      have eq : tagOrBits (mem (.localSlot 4)) = some (reg 10) := guard
      have tag : reg 10 = if len.isSome then 0 else 1 := by
        rw [slot₀] at eq
        cases len <;> exact (Option.some.inj eq).symm
      exact matches_slot (copied slot₀ col) tag
    rw [here] at hit
    have impossible : source 71 7 = none := rfl
    rw [impossible] at hit
    contradiction
  generalize endEq : bb.exit = term at other ⊢
  cases term <;> try trivial
  intro bad
  rcases cases_of sel with rfl|rfl <;> contradiction
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcParameterBranches
