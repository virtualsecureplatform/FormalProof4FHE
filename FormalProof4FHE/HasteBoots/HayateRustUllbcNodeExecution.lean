module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcNodeResult

@[expose] public section
/-!
# Identify every returning execution of the release Merkle node hash
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcNodeExecution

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
open HayateRustUllbcNodeResult (reset drop_hash result)
open HayateRustUllbcNodeHeader (start progress)
open HayateRustUllbcNodeAbsorb (first)
open HayateRustUllbcNodeFields (entered)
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
inductive Frame (base : Heap) (q : Args) (read : Read) : Option Nat → Heap → Prop
  | entry {m} (h : Started base q m) : Frame base q read (some 0) m
  | fresh {m} (h : Started base q m) (owner₅ : m (.localSlot 5) = owner .shake []) :
      Frame base q read (some 2) m
  | checking {m j} (loc : j ∈ headerBlocks) (h : Checked base q j m) :
      Frame base q read (some j) m
  | header {m} (h : Checked base q 10 m) : Frame base q read (some 10) m
  | left {m} (h : Updated base q m q.head) : Frame base q read (some 11) m
  | leftView {m} (h : Borrowed base q m true) : Frame base q read (some 12) m
  | right {m} (h : Updated base q m q.mid) : Frame base q read (some 13) m
  | rightView {m} (h : Borrowed base q m false) : Frame base q read (some 14) m
  | both {m} (h : Updated base q m q.packet) : Frame base q read (some 15) m
  | drop {m : Heap} (zero : m (.localSlot 0) = digest (read .shake q.packet)) :
      Frame base q read (some 16) m
  | returnAt {m : Heap} (zero : m (.localSlot 0) = digest (read .shake q.packet)) :
      Frame base q read (some 17) m
  | done {m : Heap} (zero : m (.localSlot 0) = digest (read .shake q.packet)) :
      Frame base q read none m

def marked (q : Args) (read : Read) (j : Nat) (r : Next S) : Prop :=
  match j with
  | 0 => Recorded r 0 [] ⟨owner .shake [],[]⟩
  | 10 => Recorded r 10 [ptr 5,.pointer address₆ (some 6)] (update .shake q.head (.tuple []))
  | 12 => Recorded r 12 [ptr 5,q.view true] (update .shake q.mid (.tuple []))
  | 14 => Recorded r 14 [ptr 5,q.view false] (update .shake q.packet (.tuple []))
  | 15 => Recorded r 15 [ptr 5] (update .shake [] (digest (read .shake q.packet)))
  | _ => True

def Advanced (base : Heap) (q : Args) (read : Read) (j : Nat) (r : Next S) :=
  Frame base q read r.pc r.heap ∧ marked q read j r
theorem advance (safe : SafeDrop cleanup) (refs : q.references base)
    (h : Frame base q read (some j) mem)
    (ran : Ran codec eval p orders read env cleanup fuel depth j mem s r) :
    Advanced base q read j r := by
  cases h with
  | entry step =>
    obtain ⟨pc,next,owner₅,rc⟩ := created step ran
    exact ⟨pc.symm ▸ Frame.fresh next owner₅,rc⟩
  | fresh step owner₅ =>
    obtain ⟨pc,next⟩ := converted step owner₅ ran
    exact ⟨pc.symm ▸ Frame.checking (by decide +kernel) (start next),trivial⟩
  | checking loc checked =>
    obtain ⟨pc,next⟩ := progress loc checked ran
    unfold Advanced
    rw [pc]
    simp only [headerBlocks,List.mem_cons,List.not_mem_nil,or_false] at loc
    rcases loc with rfl|rfl|rfl|rfl
    · exact ⟨.checking (by decide +kernel) next,trivial⟩
    · exact ⟨.checking (by decide +kernel) next,trivial⟩
    · exact ⟨.checking (by decide +kernel) next,trivial⟩
    exact ⟨.header next,trivial⟩
  | header checked =>
    obtain ⟨pc,next,rc⟩ := first checked ran
    exact ⟨pc.symm ▸ Frame.left next,rc⟩
  | left step =>
    obtain ⟨pc,next⟩ := left_view step ran
    exact ⟨pc.symm ▸ Frame.leftView next,trivial⟩
  | leftView step =>
    obtain ⟨pc,next,rc⟩ := left_update refs step ran
    exact ⟨pc.symm ▸ Frame.right next,rc⟩
  | right step =>
    obtain ⟨pc,next⟩ := right_view step ran
    exact ⟨pc.symm ▸ Frame.rightView next,trivial⟩
  | rightView step =>
    obtain ⟨pc,next,rc⟩ := right_update refs step ran
    exact ⟨pc.symm ▸ Frame.both next,rc⟩
  | both step =>
    obtain ⟨pc,zero,rc⟩ := reset step ran
    exact ⟨pc.symm ▸ Frame.drop zero,rc⟩
  | drop zero =>
    obtain ⟨pc,out⟩ := drop_hash safe zero ran
    exact ⟨pc.symm ▸ Frame.returnAt out,trivial⟩
  | returnAt zero =>
    obtain ⟨pc,out⟩ := result zero ran
    exact ⟨pc.symm ▸ Frame.done out,trivial⟩
theorem step_frame (safe : SafeDrop cleanup) (refs : q.references base)
    (start : Frame base q read (some j) mem) (hit : source method j = some bb)
    (ran : block (handler (libraryAt codec eval p orders read env) cleanup fuel depth)
      cleanup method bb mem s = some r) :
    Advanced base q read j r := by
  apply advance safe refs start (eval := eval) (p := p) (orders := orders)
    (env := env) (fuel := fuel) (depth := depth) (s := s) (codec := codec)
  rw [Ran,raw,hit]
  exact ran

theorem finished (safe : SafeDrop cleanup) (refs : q.references base)
    (start : Frame base q read pc mem)
    (ok : run (handler (libraryAt codec eval p orders read env) cleanup fuel depth)
      cleanup method gas pc mem s = some (post,s')) :
    Frame base q read none post := by
  induction gas generalizing pc mem s with
  | zero =>
    cases pc <;> cases ok
    exact start
  | succ gas ih =>
    cases pc with
    | none => cases ok; exact start
    | some j =>
      rw [run] at ok
      obtain ⟨bb,hit,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨r,ran,tail⟩ := Option.bind_eq_some_iff.mp ok
      exact ih (step_frame safe refs start hit ran).1 tail

/-- The release body returns SHAKE of the domain byte, level,
    little-endian index, left digest and right digest, for every
    normal execution at any fuel and nesting depth. -/
theorem returned (safe : SafeDrop cleanup) (refs : q.references base)
    (ok : run (handler (libraryAt codec eval p orders read env) cleanup fuel depth)
      cleanup method gas (some 0) (enter method base q.values) s = some (post,s')) :
    post (.localSlot 0) = digest (read .shake q.packet) := by
  have last := finished safe refs (.entry (entered base q)) ok
  cases last with
  | done zero => exact zero
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcNodeExecution
