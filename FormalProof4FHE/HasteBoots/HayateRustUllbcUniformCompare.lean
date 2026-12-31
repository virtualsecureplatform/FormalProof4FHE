module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUniformReject

@[expose] public section
/-!
# Digest inequality, rejection and preservation of the consumed prefix
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUniformCompare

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


open HayateRustUllbcUniformFrame
open HayateRustUllbcParameterServices (remaining takeOne)
variable {x : Test} {f : Side}
open HayateRustUllbcUniformState

open HayateRustUllbcParameterServices (unequal)
open HayateRustUllbcRootCompare (different)
open HayateRustUllbcUniformReject (Accept rejected)

def movedHeap (f : Side) (mem : Heap) :=
  ((moves (method f) (f.pick 34 26) mem).map Prod.snd).getD mem

theorem answer_ne (ha : a.load mem = some (digest expected)) (hb : b.load mem = some (digest z)) :
    response codec p read s (method f) (f.pick 34 26) mem [.pointer a none,.pointer b none] =
      some (⟨.bits (different expected z).toNat,[]⟩,s) := by
  cases f <;> change (unequal mem [.pointer a none,.pointer b none]).map _ = _
  all_goals
    rw [unequal,HayateRustUllbcDigestAdapters.compared ha hb]
    by_cases e : expected = z <;> simp [different,e]

theorem compare (fr : Active f x base mem n)
    (val : mem (.localSlot (f.pick 39 26)) = tested f (x.current f n))
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) (f.pick 34 26) mem s r) :
    Advanced f x base n (f.pick 34 26) r := by
  let m := movedHeap f (replace mem (.localSlot (f.pick 39 26)) (tested f (x.current f n)))
  let vs := [ptr (f.pick 38 25),ptr 2]
  have moved : moves (method f) (f.pick 34 26) mem =
      some (request (method f) (f.pick 34 26) vs,m) := by
    conv => lhs; rw [← overwrite val]
    cases f <;> rfl
  have ha : (rootAt (f.pick 38 25)).load m = some (digest (x.current f n)) := by cases f <;> rfl
  have hb : (rootAt 2).load m = some (digest x.anchor) := by
    cases f <;> change (mem (.localSlot 2)).present = _ <;> rw [fr.head] <;> rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by cases f <;> decide +kernel) ran moved
    (answer_ne ha hb) (changed := m) rfl
  unfold Advanced
  rw [pos,heap]
  cases f <;> refine ⟨rfl,Phase.decide ⟨⟨?_,fr.head⟩,fr.iter,fr.bound,fr.seen⟩ rfl rfl⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

theorem choose (safe : SafeDrop cleanup) (fr : Active f x base mem n)
    (val : mem (.localSlot (f.pick 39 26)) = tested f (x.current f n))
    (neq : mem (.localSlot (f.pick 36 23)) = .bits (differs f x n).toNat)
    (ran : block h cleanup (method f) (raw (method f) (f.pick 37 29)) mem s = some r)
    (ok : Agrees f x ∨ Accept h cleanup f r.pc r.heap r.state) :
    Advanced f x base n (f.pick 37 29) r := by
  by_cases eq : x.current f n = x.anchor
  · simp [differs,different,eq] at neq
    rw [← overwrite neq] at ran
    cases f <;> cases ran <;>
      refine ⟨rfl,.same ⟨⟨?_,fr.head⟩,fr.iter,fr.bound,fr.seen⟩ val eq⟩
    all_goals
      intro q
      refine Eq.trans ?_ (fr.im q)
      cases q <;> rfl
  rcases ok with all|tail
  · exact (eq (all n fr.bound)).elim
  simp [differs,different,eq] at neq
  rw [← overwrite neq] at ran
  exfalso
  cases f <;> cases ran
  · exact rejected safe (z := x.current .role0 n) (by exact val) tail
  exact rejected safe (z := x.current .role2 n) (by exact val) tail

theorem extend (fr : Active f x base mem n) (ok : x.current f n = x.anchor)
    (val : mem (.localSlot (f.pick 39 26)) = tested f (x.current f n))
    (ran : block h cleanup (method f) (raw (method f) (f.pick 40 32)) mem s = some r) :
    Advanced f x base n (f.pick 40 32) r := by
  have seen : ∀ i, i < n+1 → x.current f i = x.anchor := by
    intro i lt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with h|rfl
    · exact fr.seen _ h
    exact ok
  rw [← overwrite val] at ran
  cases f <;> cases ran <;> refine ⟨rfl,.back ⟨⟨?_,fr.head⟩,fr.iter,fr.bound,seen⟩⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

theorem repeat_loop (fr : Loop f x base mem (n+1))
    (ran : block h cleanup (method f) (raw (method f) (f.pick 43 35)) mem s = some r) :
    Advanced f x base n (f.pick 43 35) r := by
  cases f <;> cases ran <;> refine ⟨rfl,.loop ⟨⟨?_,fr.head⟩,fr.iter,fr.bound,fr.seen⟩⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUniformCompare
