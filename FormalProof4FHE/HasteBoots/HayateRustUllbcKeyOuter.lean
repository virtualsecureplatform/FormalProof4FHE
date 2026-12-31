module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcKeyAdapter

@[expose] public section
/-!
# Successful br_oracles and ks_oracles preserve every column
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcKeyOuter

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
open HayateRustUllbcKeyAdapter (inner Fixed)
open HayateRustUllbcGuardTail (later)

def pathIds : List Nat := [0,2,4]
def successor : Nat → Option Nat
  | 0 => some 2
  | 2 => some 4
  | _ => none

inductive Phase (f : Side) (x : Input) (base mem : Heap) : Option Nat → Prop
  | init (fr : Live x base mem) : Phase f x base mem (some 0)
  | received (out : mem (.localSlot 3) = packed f ((inner f x).batch f))
      (eq : x.expected = x.context) : Phase f x base mem (some 2)
  | mapped (out : mem (.localSlot 0) = lifted ((inner f x).batch f))
      (eq : x.expected = x.context) : Phase f x base mem (some 4)
  | finished (out : mem (.localSlot 0) = lifted ((inner f x).batch f))
      (eq : x.expected = x.context) : Phase f x base mem none

def Advanced (f : Side) (x : Input) (base : Heap) (j : Nat) (r : Next S) :=
  r.pc = successor j ∧ Phase f x base r.heap r.pc

theorem start (f : Side) (x : Input) (base : Heap) :
    Phase f x base (enter (wrapper f) base x.args) (some 0) := by
  cases f <;> exact .init ⟨mirror _ _ _,rfl,rfl⟩

theorem live (state : Phase f x base mem (some j)) : j ∈ pathIds := by
  cases state <;> decide

theorem advance (fixed : Fixed (libraryAt codec full eval p orders read env) cleanup fuel f x base)
    (start : Phase f x base mem (some j))
    (ran : Ran codec full eval p orders read env cleanup fuel depth (wrapper f) j mem s r)
    (future : later (wrapper f) r.pc r.heap) : Advanced f x base j r := by
  cases start with
  | init fr =>
    obtain ⟨pos,zero,eq⟩ := HayateRustUllbcKeyAdapter.borrowed fr fixed ran future
    exact ⟨pos,pos.symm ▸ Phase.received zero eq⟩
  | received val eq =>
    let m := replace mem (.localSlot 3) (packed f ((inner f x).batch f))
    let h := handler (libraryAt codec full eval p orders read env) cleanup fuel depth
    let b := block h cleanup (wrapper f) (raw (wrapper f) 2) m s
    have ex : r = b.getD ⟨none,mem,s,none⟩ := by
      apply Option.some.inj
      rw [← ran]
      conv => lhs; rw [← overwrite val]
      cases f <;> rfl
    rw [ex]
    cases f <;> exact ⟨rfl,.mapped rfl eq⟩
  | mapped val eq =>
    rw [← overwrite val] at ran
    cases f <;> cases ran <;> exact ⟨rfl,.finished rfl eq⟩

theorem step_frame (fixed : Fixed (libraryAt codec full eval p orders read env) cleanup fuel f x base)
    (start : Phase f x base mem (some j))
    (hit : source (wrapper f) j = some bb)
    (ran : block (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup (wrapper f) bb mem s = some r)
    (future : later (wrapper f) r.pc r.heap) :
    Advanced f x base j r := by
  refine advance fixed start (depth := depth) (s := s) ?_ future
  rw [Ran,raw,hit]
  exact ran

theorem finished (safe : SafeDrop cleanup)
    (fixed : Fixed (libraryAt codec full eval p orders read env) cleanup fuel f x base)
    (start : Phase f x base mem pc)
    (ok : run (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup (wrapper f) gas pc mem s = some (post,s'))
    (good : success (post (.localSlot 0)) = true) :
    post (.localSlot 0) = lifted ((inner f x).batch f) ∧ x.expected = x.context := by
  induction gas generalizing pc mem s with
  | zero =>
    cases pc <;> cases ok
    cases start
    exact ⟨by assumption,by assumption⟩
  | succ gas ih =>
    cases pc with
    | none =>
      cases ok
      cases start
      exact ⟨by assumption,by assumption⟩
    | some j =>
      obtain ⟨bb,r,hit,one,tail⟩ := HayateRustUllbcDriver.split ok
      have future := HayateRustUllbcGuardRun.continuation safe
        (by cases f <;> decide) tail (fun _ _ => good)
      exact ih (step_frame fixed start hit one future).2 tail

theorem validate (safe : SafeDrop cleanup)
    (fixed : Fixed (libraryAt codec full eval p orders read env) cleanup fuel f x base)
    (ok : run (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup (wrapper f) gas (some 0) (enter (wrapper f) base x.args) s = some (post,s'))
    (good : success (post (.localSlot 0)) = true) :
    post (.localSlot 0) = lifted ((inner f x).batch f) ∧ x.expected = x.context :=
  finished safe fixed (start _ _ _) ok good

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcKeyOuter
