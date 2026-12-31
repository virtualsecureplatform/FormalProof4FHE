module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUsedFlow

@[expose] public section
/-!
# Comparing every later selected context with the first selected context
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUsedCompare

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
variable {idx : Nat} {expected dg : Output}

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


open HayateRustUllbcRosterFrame (Entry Batch answerOf)
open HayateRustUllbcUsedServices (canonical)

open HayateRustUllbcUsedModel
variable {f : Backend} {x : Data} {e : Entry} {use : Bool} {js : List Nat}
    {as₀ bs : List Nat} {prior : Output}

open HayateRustUllbcUsedFrame
open HayateRustUllbcUsedProperties (lookup_valid checked_valid skip more fresh found)
open HayateRustUllbcUsedServices (scan nextRow)
local notation "pick" => HayateRustUllbcUsedServices.index
variable {m : Nat}

open HayateRustUllbcUsedState
open HayateRustUllbcUsedReject (Accept)

open HayateRustUllbcParameterServices (unequal)
open HayateRustUllbcRootCompare (different)

def movedHeap (f : Backend) (mem : Heap) :=
  ((moves (method f) 31 mem).map Prod.snd).getD mem

theorem answer_ne (ha : a.load mem = some (digest expected)) (hb : b.load mem = some (digest z)) :
    response codec p read s (method f) 31 mem [.pointer a none,.pointer b none] =
      some (⟨.bits (different expected z).toNat,[]⟩,s) := by
  cases f <;> change (unequal mem [.pointer a none,.pointer b none]).map _ = _
  all_goals
    rw [unequal,HayateRustUllbcDigestAdapters.compared ha hb]
    by_cases e : expected = z <;> simp [different,e]

theorem compare (fr : Current x base mem n e) (hit : x.anchor n = some z)
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 31 mem s r) :
    Advanced f x base n 31 r := by
  let m := movedHeap f (replace mem (.localSlot 5) (baseValue (some z)))
  let vs := [ptr 31,ptr 21]
  have moved : moves (method f) 31 mem = some (request (method f) 31 vs,m) := by
    conv => lhs; rw [← overwrite fr.prev,hit]
    cases f <;> rfl
  have ha : (rootAt 31).load m = some (digest z) := by cases f <;> rfl
  have hb : (rootAt 21).load m = some (digest e.result) := by
    cases f <;> change (mem (.localSlot 21)).present = _ <;> rw [fr.context] <;> rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by cases f <;> decide +kernel) ran moved
    (answer_ne ha hb) (changed := m) rfl
  unfold Advanced
  rw [pos,heap]
  have eq : baseValue (some z) = baseValue (x.anchor n) := by rw [hit]
  cases f <;> refine ⟨rfl,.different ⟨⟨⟨⟨⟨⟨?_,fr.src,fr.used,fr.vals⟩,
    fr.seen,eq,fr.checked⟩,fr.iter,fr.row⟩,fr.number,fr.elem⟩,fr.active⟩,fr.context⟩ rfl hit⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

theorem choose (safe : SafeDrop cleanup) (fr : Current x base mem n e)
    (val : mem (.localSlot 32) = bit (different z e.result)) (hit : x.anchor n = some z)
    (ran : block h cleanup (method f) (raw (method f) 34) mem s = some r)
    (ok : Valid x ∨ Accept f h cleanup r.pc r.heap r.state) :
    Advanced f x base n 34 r := by
  by_cases eq : z = e.result
  · have pass : Compared x n e := by
      intro k hk
      exact (Option.some.inj (hk.symm.trans hit)).trans eq
    have prev : mem (.localSlot 5) = baseValue (x.anchor (n+1)) := by
      rw [more fr.row fr.active pass,fr.prev,hit,eq]
    simp [different,eq] at val
    rw [← overwrite val] at ran
    cases f <;> cases ran <;> refine ⟨rfl,.same
      ⟨⟨?_,fr.src,fr.used,fr.vals⟩,fr.seen,prev,fr.checked,fr.iter,fr.row,fr.number,
        fr.elem,fr.active,pass⟩⟩
    all_goals
      intro q
      refine Eq.trans ?_ (fr.im q)
      cases q <;> rfl
  rcases ok with all|tail
  · exact (eq ((checked_valid all fr.row fr.active).1 z hit)).elim
  simp [different,eq] at val
  rw [← overwrite val] at ran
  exfalso
  cases f <;> cases ran <;> exact HayateRustUllbcUsedReject.context safe tail

theorem continue_loop (fr : Searching x base mem n e)
    (ran : block h cleanup (method f) (raw (method f) 38) mem s = some r) :
    Advanced f x base n 38 r := by
  cases f <;> cases ran <;>
    refine ⟨rfl,.search ⟨⟨?_,fr.src,fr.used,fr.vals⟩,fr.seen,fr.prev,fr.checked,fr.iter,fr.row,fr.number,fr.elem,fr.active,fr.pass⟩⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUsedCompare
