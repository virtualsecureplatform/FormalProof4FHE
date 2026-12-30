module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcNodeAbsorb

@[expose] public section
/-!
# Recover the left and right digest slices and the exact SHAKE history
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcNodeChildren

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
open HayateRustUllbcNodeAbsorb (pair_after absorb)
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
structure Borrowed (base : Heap) (q : Args) (mem : Heap) (left : Bool) : Prop
    extends Updated base q mem (if left then q.head else q.mid) where
  receiver : mem (.localSlot (if left then 28 else 33)) = ptr 5
  digestRef : mem (.localSlot (if left then 30 else 35)) = q.view left

theorem left_view (h : Updated base q mem q.head)
    (ran : Ran codec eval p orders read env cleanup fuel depth 11 mem s r) :
    r.pc = some 12 ∧ Borrowed base q r.heap true := by
  let a := address push q.left
  let m := afterMoves 11 (replace mem (.localSlot 3) (.pointer a none))
  have moved : moves 11 mem = some (request 11 [.pointer a none],m) := by
    conv => lhs; rw [← overwrite h.three]
    rfl
  have answer : response read 11 m [.pointer a none] = some ⟨q.view true,[]⟩ := by
    rw [response,as_ref]
    rfl
  obtain ⟨heap,pos,_⟩ := assigned (by decide +kernel) ran moved answer (changed := m) rfl
  rw [heap]
  refine ⟨pos,⟨⟨⟨?_,rfl,h.four⟩,h.owner₅⟩,rfl,rfl⟩⟩
  intro z
  exact Eq.trans (by cases z <;> rfl) (h.visible z)

theorem left_update (refs : q.references base) (h : Borrowed base q mem true)
    (ran : Ran codec eval p orders read env cleanup fuel depth 12 mem s r) :
    r.pc = some 13 ∧ Updated base q r.heap q.mid ∧
      Recorded r 12 [ptr 5,q.view true] (update .shake q.mid (.tuple [])) := by
  let m := afterMoves 12 (edit mem [(28,ptr 5),(30,q.view true)])
  have moved : moves 12 mem = some (request 12 [ptr 5,q.view true],m) := by
    conv => lhs; rw [← overwrite h.digestRef,← overwrite h.receiver]
    rfl
  have inputs : Pair base q m :=
    pair_after h.toPair (by intro z; cases z <;> rfl) rfl rfl
  exact absorb (.inr (.inl rfl)) ran moved inputs h.owner₅ (moved_bytes inputs.visible refs.1)
theorem right_view (h : Updated base q mem q.mid)
    (ran : Ran codec eval p orders read env cleanup fuel depth 13 mem s r) :
    r.pc = some 14 ∧ Borrowed base q r.heap false := by
  let a := address push q.right
  let m := afterMoves 13 (replace mem (.localSlot 4) (.pointer a none))
  have moved : moves 13 mem = some (request 13 [.pointer a none],m) := by
    conv => lhs; rw [← overwrite h.four]
    rfl
  have answer : response read 13 m [.pointer a none] = some ⟨q.view false,[]⟩ := by
    rw [response,as_ref]
    rfl
  obtain ⟨heap,pos,_⟩ := assigned (by decide +kernel) ran moved answer (changed := m) rfl
  rw [heap]
  refine ⟨pos,⟨⟨⟨?_,h.three,rfl⟩,h.owner₅⟩,rfl,rfl⟩⟩
  intro z
  exact Eq.trans (by cases z <;> rfl) (h.visible z)

theorem right_update (refs : q.references base) (h : Borrowed base q mem false)
    (ran : Ran codec eval p orders read env cleanup fuel depth 14 mem s r) :
    r.pc = some 15 ∧ Updated base q r.heap q.packet ∧
      Recorded r 14 [ptr 5,q.view false] (update .shake q.packet (.tuple [])) := by
  let m := afterMoves 14 (edit mem [(33,ptr 5),(35,q.view false)])
  have moved : moves 14 mem = some (request 14 [ptr 5,q.view false],m) := by
    conv => lhs; rw [← overwrite h.digestRef,← overwrite h.receiver]
    rfl
  have inputs : Pair base q m :=
    pair_after h.toPair (by intro z; cases z <;> rfl) rfl rfl
  exact absorb (.inr (.inr rfl)) ran moved inputs h.owner₅ (moved_bytes inputs.visible refs.2)
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcNodeChildren
