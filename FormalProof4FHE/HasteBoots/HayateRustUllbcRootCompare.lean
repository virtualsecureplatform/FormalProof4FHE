module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRootCopy

@[expose] public section
/-!
# Evaluate the native 64-byte comparison and follow both branch outcomes
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRootCompare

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
open HayateRustUllbcParameterServices (stringValue)
open HayateRustUllbcExit (branch)
open HayateRustUllbcForwardArguments (AtCall)
open HayateRustUllbcContextFrame (afterMoves)
open HayateRustUllbcDigestReturns (relocated)
open HayateRustUllbcForwardChoice (proceed)
variable {idx size : Nat} {tree expected dg : Output}
open HayateRustUllbcRootFrame (method commitment Batch element acc result Stored Frame Cursor Active)
open HayateRustUllbcExit (asserted readBits success)
open HayateRustUllbcBindFrame (equal equal_eq)
variable {x : Batch}
open HayateRustUllbcRootLoads (load_root load_tree load_index load_count load_context preserve less lower upper)
open HayateRustUllbcForwardFrames (pop_flag)
open HayateRustUllbcRootSelect (treePtr Pick Choice)
open HayateRustUllbcRootIndex (Index Count)

open HayateRustUllbcRootChild (Called child)
open HayateRustUllbcRootMoves (values)
open HayateRustUllbcRootBound (Bound Checked)
open HayateRustUllbcRootCopy (ready)
open HayateRustUllbcParameterServices (unequal)

def different (a b : Output) : Bool := (decide (a = b)).toNat == 0

structure Compared (x : Batch) (base mem : Heap) (n : Nat) (expected z : Output) : Prop
    extends Active x base mem n where
  root : mem (.localSlot 42) = digest z
  flag₀ : mem (.localSlot 46) = .bits (different expected z).toNat

theorem answer_ne (ha : a.load mem = some (digest expected)) (hb : b.load mem = some (digest z)) :
    response codec p read s method 22 mem [.pointer a none,.pointer b none] =
      some (⟨.bits (different expected z).toNat,[]⟩,s) := by
  change (unequal mem [.pointer a none,.pointer b none]).map _ = _
  rw [unequal,HayateRustUllbcDigestAdapters.compared ha hb]
  by_cases e : expected = z <;> simp [different,e]

theorem compare (ok : Stored x base) (fr : Checked x base mem n expected)
    (got : x.cs[n]? = some z)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 22 mem s r) :
    Compared x base r.heap n expected z ∧ r.pc = some 23 := by
  have ha : (rootAt 20).load (ready mem z) = some (digest expected) := by
    change (mem (.localSlot 20)).present = _
    rw [fr.expected]
    rfl
  have hb : (rootAt 42).load (ready mem z) = some (digest z) := rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran
    (HayateRustUllbcRootCopy.moved ok fr got) (answer_ne ha hb) (changed := ready mem z) rfl
  rw [heap,pos]
  refine ⟨⟨⟨⟨⟨?_,fr.flag,fr.ctx,fr.cs,fr.ts,fr.ix,fr.sz⟩,fr.seen,fr.index,fr.le⟩,fr.live⟩,rfl,rfl⟩,rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem choose (fr : Compared x base mem n expected z)
    (ran : block h cleanup method (raw method 23) mem s = some r) :
    (r.pc = some 25 ∧ expected = z ∧ Active x base r.heap n ∧
      r.heap (.localSlot 42) = digest z) ∨ (r.pc = some 24 ∧ expected ≠ z) := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  cases body
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  have term : (raw method 23).exit = .bool (.move (.slot 46 2098)) 24 25 := rfl
  rw [term] at go
  rcases branch go with ⟨got,pos⟩|⟨got,pos⟩
  · have bit : (different expected z).toNat = 0 := by
      rw [← overwrite fr.flag₀] at got
      exact (Prod.mk.inj (Option.some.inj got)).1
    rw [pop_flag got]
    refine .inl ⟨pos,?_,⟨⟨⟨?_,fr.flag,fr.ctx,fr.cs,fr.ts,fr.ix,fr.sz⟩,fr.seen,fr.index,fr.le⟩,fr.live⟩,fr.root⟩
    · by_contra bad
      simp [different,bad] at bit
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl
  have bit : (different expected z).toNat = 1 := by
    rw [← overwrite fr.flag₀] at got
    exact (Prod.mk.inj (Option.some.inj got)).1
  refine .inr ⟨pos,fun e => ?_⟩
  simp [different,e] at bit

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRootCompare
