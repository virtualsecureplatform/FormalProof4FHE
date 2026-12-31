module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUniformResults

@[expose] public section
/-!
# Four array bounds checks and the two fixed arrays passed to IntoIterator
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUniformCollect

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

open HayateRustUllbcUniformFields

theorem select0 (st : Stored .role0 x base) (fr : StartFrame x base mem)
    (ran : block h cleanup (method .role0) (raw (method .role0) 9) mem s = some r) :
    Advanced .role0 x base 0 9 r := by
  rw [block,body58_9 st fr.toLive] at ran
  cases ran
  refine ⟨rfl,.picked rfl ⟨⟨⟨?_,fr.arg⟩,fr.head⟩,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem select1 (st : Stored .role0 x base) (fr : Picked x base mem)
    (ix : mem (.localSlot 19) = .bits 0)
    (ran : block h cleanup (method .role0) (raw (method .role0) 13) mem s = some r) :
    Advanced .role0 x base 0 13 r := by
  rw [block,body58_13 st fr.toLive ix] at ran
  cases ran
  refine ⟨rfl,.six rfl ⟨⟨⟨⟨?_,fr.arg⟩,fr.head⟩,fr.second,fr.third,fr.fourth,fr.fifth,fr.mono⟩,rfl⟩ rfl rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem select2 (st : Stored .role0 x base) (fr : Six x base mem)
    (ix : mem (.localSlot 22) = .bits 1)
    (ran : block h cleanup (method .role0) (raw (method .role0) 16) mem s = some r) :
    Advanced .role0 x base 0 16 r := by
  rw [block,body58_16 st fr.toLive ix] at ran
  cases ran
  refine ⟨rfl,.seven rfl ⟨⟨⟨⟨⟨?_,fr.arg⟩,fr.head⟩,fr.second,fr.third,fr.fourth,fr.fifth,fr.mono⟩,fr.sixth⟩,rfl⟩ rfl rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem select3 (st : Stored .role0 x base) (fr : Seven x base mem)
    (ix : mem (.localSlot 25) = .bits 2)
    (ran : block h cleanup (method .role0) (raw (method .role0) 19) mem s = some r) :
    Advanced .role0 x base 0 19 r := by
  rw [block,body58_19 st fr.toLive ix] at ran
  cases ran
  refine ⟨rfl,.eight rfl ⟨⟨⟨⟨⟨⟨?_,fr.arg⟩,fr.head⟩,fr.second,fr.third,fr.fourth,fr.fifth,fr.mono⟩,fr.sixth⟩,fr.seventh⟩,rfl⟩ rfl rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

def saved (x : Test) := [(13,x.ref 1),(14,x.ref 2),(15,x.ref 3),(16,x.ref 4),
    (17,x.ref 10),(18,x.ref 6),(21,x.ref 7),(24,x.ref 8)]

theorem restore (fr : Eight x base mem) : edit mem (saved x) = mem := by
  simp only [edit,saved,List.foldl_cons,List.foldl_nil]
  rw [overwrite fr.second,overwrite fr.third,overwrite fr.fourth,overwrite fr.fifth,
    overwrite fr.mono,overwrite fr.sixth,overwrite fr.seventh,overwrite fr.eighth]

theorem main_iter (st : Stored .role0 x base) (fr : Eight x base mem)
    (ix : mem (.localSlot 28) = .bits 3)
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method .role0) 21 mem s r) :
    Advanced .role0 x base 0 21 r := by
  rw [Ran,block,← List.take_append_drop 2 (raw (method .role0) 21).body,
    List.foldlM_append,body58_21 st fr.toLive ix,← restore fr] at ran
  cases ran
  refine ⟨rfl,.iter ⟨?_,fr.head⟩ rfl rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem final_iter (st : Stored .role2 x base) (fr : StartFrame x base mem)
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method .role2) 9 mem s r) :
    Advanced .role2 x base 0 9 r := by
  rw [Ran,block,← List.take_append_drop 14 (raw (method .role2) 9).body,
    List.foldlM_append,body77_9 st fr.toLive] at ran
  cases ran
  refine ⟨rfl,.iter ⟨?_,fr.head⟩ rfl rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem begin_loop (fr : Held x base mem) (ready : mem (.localSlot 11) = x.iter f 0)
    (ran : block h cleanup (method f) (raw (method f) (f.pick 23 13)) mem s = some r) :
    Advanced f x base 0 (f.pick 23 13) r := by
  rw [← overwrite ready] at ran
  cases f <;> cases ran <;>
    refine ⟨rfl,.loop ⟨⟨?_,fr.head⟩,rfl,Nat.zero_le _,fun i hi => (Nat.not_lt_zero i hi).elim⟩⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUniformCollect
