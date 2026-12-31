module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcKeyReject

@[expose] public section
/-!
# Compare the complete matrix digest with the descriptor context
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcKeyCompare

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

open HayateRustUllbcParameterServices (unequal)
open HayateRustUllbcKeyReject (Accept rejected)

def movedHeap (f : Side) (mem : Heap) :=
  ((moves (method f) 6 mem).map Prod.snd).getD mem

theorem answer_ne (ha : a.load mem = some (digest x.expected)) (hb : b.load mem = some (digest x.context)) :
    response codec p read s (method f) 6 mem [.pointer a none,.pointer b none] =
      some (⟨.bits (different x).toNat,[]⟩,s) := by
  cases f <;> change (unequal mem [.pointer a none,.pointer b none]).map _ = _
  all_goals
    rw [unequal,HayateRustUllbcDigestAdapters.compared ha hb]
    by_cases e : x.expected = x.context <;> simp [different,HayateRustUllbcRootCompare.different,e]

theorem compare (stored : Stored f x base) (fr : Live x base mem)
    (val : mem (.localSlot 6) = tested f x.expected)
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 6 mem s r) :
    Advanced f x base 6 r := by
  let m := movedHeap f (replace (replace mem (.localSlot 6) (tested f x.expected))
    (.localSlot 2) x.descriptor)
  let b := address push (fieldAt f x.key 1)
  let vs := [ptr 5,Datum.pointer b none]
  have moved : moves (method f) 6 mem = some (request (method f) 6 vs,m) := by
    conv => lhs; rw [← overwrite val]
    have key : replace mem (.localSlot 6) (tested f x.expected) (.localSlot 2) = x.descriptor :=
      fr.key
    conv => lhs; rw [← overwrite key]
    cases f <;> rfl
  have im : Mirror base m := by
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases f <;> cases q <;> rfl
  have ha : (rootAt 5).load m = some (digest x.expected) := by cases f <;> rfl
  have hb : b.load m = some (digest x.context) := by
    have val := (visible im).load stored.context
    rwa [relocated] at val
  obtain ⟨heap,pos,_⟩ := assigned_result (by cases f <;> decide +kernel) ran moved
    (answer_ne ha hb) (changed := m) rfl
  unfold Advanced
  rw [pos,heap]
  cases f <;> refine ⟨rfl,Phase.decide ⟨?_,fr.param,rfl⟩ rfl rfl⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

theorem choose (fr : Live x base mem)
    (val : mem (.localSlot 6) = tested f x.expected)
    (neq : mem (.localSlot 3) = .bits (different x).toNat)
    (ran : block h cleanup (method f) (raw (method f) 10) mem s = some r)
    (ok : x.expected = x.context ∨ Accept h cleanup f r.pc r.heap r.state) :
    Advanced f x base 10 r := by
  by_cases eq : x.expected = x.context
  · simp [different,HayateRustUllbcRootCompare.different,eq] at neq
    rw [← overwrite neq] at ran
    cases f <;> cases ran <;> refine ⟨rfl,.same ⟨?_,fr.param,fr.key⟩ val eq⟩
    all_goals
      intro q
      refine Eq.trans ?_ (fr.im q)
      cases q <;> rfl
  have tail := ok.resolve_left eq
  simp [different,HayateRustUllbcRootCompare.different,eq] at neq
  rw [← overwrite neq] at ran
  exfalso
  cases f <;> cases ran <;> exact rejected (z := x.expected) (by exact val) tail

theorem extend (fr : Live x base mem) (ok : x.expected = x.context)
    (val : mem (.localSlot 6) = tested f x.expected)
    (ran : block h cleanup (method f) (raw (method f) 13) mem s = some r) :
    Advanced f x base 13 r := by
  rw [← overwrite val] at ran
  cases f <;> cases ran <;> refine ⟨rfl,.ready ⟨?_,fr.param,fr.key⟩ ok⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcKeyCompare
