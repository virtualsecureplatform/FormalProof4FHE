module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcKeyWrapSites

@[expose] public section
/-!
# Successful branch correspondence for both key types and their wrappers
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcKeyGuards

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
set_option maxHeartbeats 3200000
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
variable {n₀ d₀ : Nat} {bytes : Bytes}
open HayateRustUllbcParameterServices (stringValue)
open HayateRustUllbcExit (branch)
open HayateRustUllbcForwardArguments (AtCall)
open HayateRustUllbcContextFrame (afterMoves)
open HayateRustUllbcDigestReturns (relocated)
open HayateRustUllbcForwardChoice (proceed)
variable {idx size : Nat} {expected dg : Output}

open HayateRustUllbcFixedDrops (Owned)
open HayateRustUllbcPathData (Tree path path_owned owned_value)
open HayateRustUllbcExit (success)
open HayateRustUllbcVectors (items)
variable {row : List Datum} {ds : List Output}
open HayateRustUllbcStackedServices renaming bytes → wordArray
open HayateRustUllbcDigestAdapters (field as_ref)
open TranscriptFrame (littleEndian)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcWriteback (reply reply_iff)


open HayateRustUllbcKeyServices (columns shifted_columns)
open HayateRustUllbcKeyFrame
variable {x : Input} {f : Side}
open HayateRustUllbcKeyState

open HayateRustUllbcKeyAdapter (inner)
open HayateRustUllbcBlock (beforeExit)
open HayateRustUllbcCapture (capture Segment captured)
open HayateRustMir (Register)
variable {reg tags : Register} {svc : Service} {seg : Segment} {outer : Bool}

local notation "Aligned" => HayateRustUllbcBranchReads.Agrees

def node (f : Side) (outer : Bool) := if outer then wrapper f else method f
def desc (f : Side) (outer : Bool) (x : Input) := if outer then inner f x else x
def result (f : Side) (outer : Bool) (v : Datum) := if outer then lifted v else packed f v
def returned (f : Side) (outer : Bool) (x : Input) :=
  result f outer ((desc f outer x).batch f)
def route (outer : Bool) := if outer then HayateRustUllbcKeyOuter.pathIds else pathIds
def nextPc (outer : Bool) := if outer then HayateRustUllbcKeyOuter.successor else successor
def Frame (f : Side) (outer : Bool) (x : Input) (base mem : Heap) (pc : Option Nat) :=
  if outer then HayateRustUllbcKeyOuter.Phase f x base mem pc else Phase f x base mem pc
def Advanced (f : Side) (outer : Bool) (x : Input) (base : Heap) (j : Nat) (r : Next S) :=
  r.pc = nextPc outer j ∧ Frame f outer x base r.heap r.pc

theorem exported (slot : post (.localSlot 0) = returned f outer x) :
    reply (node f outer) mem vs post = some ⟨result f outer ((desc f outer x).values f),[]⟩ := by
  cases outer
  · exact HayateRustUllbcKeyFrame.exported (x := x) slot
  exact HayateRustUllbcKeyAdapter.returned (x := x) slot

theorem start (f : Side) (outer : Bool) (x : Input) (base : Heap) :
    Frame f outer x base (enter (node f outer) base x.args) (some 0) := by
  cases outer
  · exact HayateRustUllbcKeyState.start _ _ _
  exact HayateRustUllbcKeyOuter.start _ _ _

theorem live (state : Frame f outer x base mem (some j)) : j ∈ route outer := by
  cases outer
  · exact HayateRustUllbcKeyState.live state
  exact HayateRustUllbcKeyOuter.live state

theorem entry (state : Frame f outer x base mem (some 0)) : Live x base mem := by
  cases outer <;> simp only [Frame,Bool.false_eq_true,↓reduceIte] at state <;>
    cases state <;> assumption

def Required (f : Side) (outer : Bool) (j : Nat) (tags : Register) :=
  match outer,j with
  | false,5 => tags 10 = 0
  | false,10 => tags 3 = 0
  | false,13 => tags (f.pick 27 26) = 0
  | false,23 | true,4 => tags 0 = 0
  | _,_ => True

theorem observed_first (slot : mem (.localSlot 6) = tested f z)
    (reads : capture svc cleanup (method f) (raw (method f) 5) mem = some seg) :
    beforeExit (method f) (raw (method f) 5) seg.last (.localSlot 10) =
      .bits 0 := by
  have seen := (captured reads).1
  rw [← overwrite slot] at seen
  cases f
  all_goals
    have last := (Prod.mk.inj (Option.some.inj seen)).2
    rw [← last]
    rfl

theorem observed_ne (slot : mem (.localSlot 3) = .bits 0)
    (reads : capture svc cleanup (method f) (raw (method f) 10) mem = some seg) :
    beforeExit (method f) (raw (method f) 10) seg.last (.localSlot 3) =
      .bits 0 := by
  have seen := (captured reads).1
  rw [← overwrite slot] at seen
  cases f
  all_goals
    have last := (Prod.mk.inj (Option.some.inj seen)).2
    rw [← last]
    rfl

theorem observed_next (slot : mem (.localSlot 6) = tested f z)
    (reads : capture svc cleanup (method f) (raw (method f) 13) mem = some seg) :
    beforeExit (method f) (raw (method f) 13) seg.last (.localSlot (f.pick 27 26)) =
      .bits 0 := by
  have seen := (captured reads).1
  rw [← overwrite slot] at seen
  cases f
  all_goals
    have last := (Prod.mk.inj (Option.some.inj seen)).2
    rw [← last]
    rfl

theorem agree_at (hit : source (node f outer) j = some bb) (all : x.expected = x.context)
    (stage : Frame f outer x base mem (some j))
    (ran : capture svc cleanup (node f outer) bb mem = some seg)
    (ready : Required f outer j tags) :
    Aligned (node f outer) (beforeExit (node f outer) bb seg.last) reg tags bb.exit := by
  have eq : bb = raw (node f outer) j := by rw [raw,hit]; rfl
  subst bb
  have go := (captured ran).2
  cases outer
  · change Phase f x base mem (some j) at stage
    change capture svc cleanup (method f) (raw (method f) j) mem = some seg at ran
    cases stage with
    | branch _ val =>
      have h := observed_first val ran
      cases f <;> intro d k addr bits <;> cases addr <;> cases h.symm.trans bits <;> exact ready
    | decide _ _ val =>
      simp [different,HayateRustUllbcRootCompare.different,all] at val
      have h := observed_ne val ran
      cases f <;> intro d k addr bits <;> cases addr <;> cases h.symm.trans bits <;> exact ready
    | same _ val _ =>
      have h := observed_next val ran
      cases f <;> intro d k addr bits <;> cases addr <;> cases h.symm.trans bits <;> exact ready
    | batched => cases f <;> exact HayateRustUllbcUniformTags.at_end go ready
    | _ => cases f <;> trivial
  change HayateRustUllbcKeyOuter.Phase f x base mem (some j) at stage
  cases stage with
  | mapped => cases f <;> exact HayateRustUllbcUniformTags.at_end go ready
  | _ => cases f <;> trivial

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcKeyGuards
