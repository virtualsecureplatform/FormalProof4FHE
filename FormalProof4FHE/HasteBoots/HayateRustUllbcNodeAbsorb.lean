module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcNodeHeader

@[expose] public section
/-!
# Establish the owner contents after the first node update
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcNodeAbsorb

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
open HayateRustUllbcFixedServices (Codec)
open HayateRustUllbcFixedCalls (raw site)
open HayateRustUllbcDigestAdapters (view equal field)
open HayateRustUllbcHashState (history_iff message_iff update_iff reset_iff effect_iff)
open TranscriptFrame (littleEndian)
open HayateRustUllbcNodeServices (method libraryAt decl response request calls answering)
open HayateRustUllbcNodeSteps (next dst moves Ran called shape)
open HayateRustUllbcFixedResponses (local_write)
open HayateRustUllbcFixedFrame (rootAt ptr)
open HayateRustUllbcHashState (message)
open HayateRustUllbcNodeFields (Args Pair Started Encoded Updated assigned afterMoves Recorded)
open HayateRustUllbcNodeHeader (Checked headerBlocks toBlock assembled address₆)
open HayateRustUllbcNodeFields (created converted)
open HayateRustUllbcDigestAdapters (as_ref moved_bytes)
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
variable {codec : Codec} {len : Option Nat}
variable {used : Nat} {reply : Reply} {cap : Nat} {xs₀ : List Datum}
variable {x₀ x₁ : Output} {lv : Fin 256} {ix : Fin (2^32)}
variable {q : Args} {init : Heap}
theorem pair_after (h : Pair base q mem)
    (im : ∀ z, after (push z) = mem (push z))
    (three : after (.localSlot 3) = mem (.localSlot 3))
    (four : after (.localSlot 4) = mem (.localSlot 4)) :
    Pair base q after :=
  ⟨fun z => (im z).trans (h.visible z),three.trans h.three,four.trans h.four⟩

/-- An update must have read exactly the supplied view. The two
    writes are the borrowed owner and the unit return slot. -/
theorem absorb (loc : j = 10 ∨ j = 12 ∨ j = 14)
    (ran : Ran codec eval p orders read env cleanup fuel depth j mem s r)
    (moved : moves j mem = some (request j [ptr 5,.pointer a (some n)],after))
    (h : Pair base q after) (five : after (.localSlot 5) = owner .shake data)
    (bytes : message after a n = some msg) :
    r.pc = some (next j) ∧ Updated base q r.heap (data ++ msg) ∧
      Recorded r j [ptr 5,.pointer a (some n)] (update .shake (data ++ msg) (.tuple [])) := by
  let ans := update .shake (data ++ msg) (.tuple [])
  have load : (rootAt 5).load after = some (owner .shake data) := by
    rw [rootAt,Address.load,five]
    rfl
  have used : HayateRustUllbcHashState.eval read after .shake .update
      [ptr 5,.pointer a (some n)] = some ans :=
    update_iff.mpr ⟨data,msg,load,message_iff.mp bytes,rfl⟩
  have result : response read j after [ptr 5,.pointer a (some n)] = some ans := by
    rcases loc with rfl|rfl|rfl <;> exact used
  have write : effects after [ptr 5,.pointer a (some n)] ans.changes =
      some (replace after (.localSlot 5) (owner .shake (data ++ msg))) := effect_iff.mpr rfl
  have here : j ∈ calls := by rcases loc with rfl|rfl|rfl <;> decide +kernel
  obtain ⟨heap,pos,rc⟩ := assigned here ran moved result write
  refine ⟨pos,?_,after,rc⟩
  rw [heap]
  rcases loc with rfl|rfl|rfl <;> exact ⟨pair_after h (by intro z; cases z <;> rfl) rfl rfl,rfl⟩

theorem first (ok : Checked base q 10 mem)
    (ran : Ran codec eval p orders read env cleanup fuel depth 10 mem s r) :
    r.pc = some 11 ∧ Updated base q r.heap q.head ∧
      Recorded r 10 [ptr 5,.pointer address₆ (some 6)] (update .shake q.head (.tuple [])) := by
  obtain ⟨m,moved,h,five,bytes⟩ := assembled ok
  exact absorb (.inl rfl) ran moved h five bytes
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcNodeAbsorb
