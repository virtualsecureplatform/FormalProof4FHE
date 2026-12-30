module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcNodeChildren

@[expose] public section
/-!
# Carry the node digest through reset, drop glue and the return slot
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcNodeResult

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
open HayateRustUllbcNodeChildren (Borrowed left_view left_update right_view right_update)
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
theorem reset (h : Updated base q mem q.packet)
    (ran : Ran codec eval p orders read env cleanup fuel depth 15 mem s r) :
    r.pc = some 16 ∧ r.heap (.localSlot 0) = digest (read .shake q.packet) ∧
      Recorded r 15 [ptr 5] (update .shake [] (digest (read .shake q.packet))) := by
  let m := afterMoves 15 mem
  have moved : moves 15 mem = some (request 15 [ptr 5],m) := rfl
  let ans := update .shake [] (digest (read .shake q.packet))
  have load : (rootAt 5).load m = some (owner .shake q.packet) := by
    rw [rootAt,Address.load,show m (.localSlot 5) = _ from h.owner₅]
    rfl
  have result : response read 15 m [ptr 5] = some ans :=
    reset_iff.mpr ⟨q.packet,load,rfl⟩
  have write : effects m [ptr 5] ans.changes =
      some (replace m (.localSlot 5) (owner .shake [])) := effect_iff.mpr rfl
  obtain ⟨heap,pos,event⟩ := assigned (by decide +kernel) ran moved result write
  rw [heap]
  exact ⟨pos,rfl,m,event⟩

theorem drop_hash (safe : SafeDrop cleanup) (zero : mem (.localSlot 0) = digest x₀)
    (ran : Ran codec eval p orders read env cleanup fuel depth 16 mem s r) :
    r.pc = some 17 ∧ r.heap (.localSlot 0) = digest x₀ := by
  let m := edit mem [(37,.vacant),(6,.vacant)]
  have term : (raw method 16).exit = .drop (.slot 5 1664) 1591 17 5 := rfl
  have body : (raw method 16).body.foldlM step mem = some m := rfl
  obtain ⟨pc,_,glue,eff⟩ := HayateRustUllbcFixedDestructors.dropped
    (p := HayateRustUllbcNodeServices.install p) (i := method) (j := 16) ran term body rfl
  exact ⟨pc,(safe glue eff).trans zero⟩

theorem result (zero : mem (.localSlot 0) = digest x₀)
    (ran : Ran codec eval p orders read env cleanup fuel depth 17 mem s r) :
    r.pc = none ∧ r.heap (.localSlot 0) = digest x₀ := by
  let m := replace mem (.localSlot 0) (digest x₀)
  let post := edit m [(5,.vacant),(26,.vacant),(23,.vacant),(20,.vacant),(17,.vacant),
      (4,.vacant),(3,.vacant),(2,.vacant),(1,.vacant)]
  have eq : r = ⟨none,post,s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    conv => lhs; rw [← overwrite zero]
    rfl
  rw [eq]
  exact ⟨rfl,rfl⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcNodeResult
