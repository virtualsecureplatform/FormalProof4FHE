module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcStackedBorrow

@[expose] public section
/-!
# Read both dimensions through the caller reference before casting to u64
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcStackedDimensions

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
open HayateRustUllbcStackedFrame
variable {x : Input}
open HayateRustUllbcStackedBorrow (member read_param)

theorem read_vars (st : Stored x base) (alive : Live x base mem)
    (hash : mem (.localSlot 11) = owner .shake (material z))
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 19 mem s r) :
    Advanced x base z read 19 r := by
  let mid := edit mem [(19,.vacant),(18,.vacant),(20,.vacant),(17,.vacant),(22,.vacant),
    (23,.vacant),(23,ptr 11),(24,.vacant),(25,.vacant),(26,.vacant),(27,.vacant),(28,.vacant),
    (29,.vacant)]
  have alive₀ : Live x base mid := ⟨HayateRustUllbcGroupFields.edited alive.im _,alive.arg⟩
  let cur := edit mid [(29,.bits x.vars),(29,.vacant),(28,.bits x.vars),(29,.vacant)]
  let m := replace cur (.localSlot 28) .vacant
  have body : (raw method 19).body.foldlM step mem = some cur := by
    change (step mid (.assign (.slot 29 827) (.use (.copy (member 1 827)) true)) >>= fun a =>
      step a (.assign (.slot 28 4652) (.cast (.scalar .usize .u64) (.move (.slot 29 827)))) >>=
        fun b => step b (.dead 29) >>= some) = _
    rw [step,HayateRustUllbcRvalue.assign,HayateRustUllbcRvalue.evaluate,HayateRustUllbcMove.take,
      HayateRustUllbcHeap.operand,read_param st alive₀]
    change some (edit mid [(29,.bits x.vars),(29,.vacant),(28,.bits (x.vars % 2^64 % 2^64)),
      (29,.vacant)]) = some cur
    rw [Nat.mod_eq_of_lt st.vars,Nat.mod_eq_of_lt st.vars]
  have moved : moves method 19 mem = some (request method 19 [.bits x.vars],m) := by
    rw [moves,body]
    rfl
  have ok : response codec p read s method 19 m [.bits x.vars] =
      some (⟨wordArray x.vars,[]⟩,s) := rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved ok (changed := m) rfl
  refine ⟨pos,?_,trivial⟩
  rw [pos,heap]
  refine Phase.count ⟨?_,alive₀.arg⟩ hash rfl rfl
  intro q
  refine Eq.trans ?_ (alive₀.im q)
  cases q <;> rfl

theorem read_width (st : Stored x base) (alive : Live x base mem)
    (hash : mem (.localSlot 11) = owner .shake (dimensions z x))
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 21 mem s r) :
    Advanced x base z read 21 r := by
  let mid := edit mem [(24,.vacant),(23,.vacant),(27,.vacant),(26,.vacant),(22,.vacant),
    (30,.vacant),(31,.vacant),(31,ptr 11),(32,.vacant),(33,.vacant),(34,.vacant),(35,.vacant),
    (36,.vacant),(37,.vacant)]
  have alive₀ : Live x base mid := ⟨HayateRustUllbcGroupFields.edited alive.im _,alive.arg⟩
  let cur := edit mid [(37,.bits x.width),(37,.vacant),(36,.bits x.width),(37,.vacant)]
  let m := replace cur (.localSlot 36) .vacant
  have body : (raw method 21).body.foldlM step mem = some cur := by
    change (step mid (.assign (.slot 37 827) (.use (.copy (member 2 827)) true)) >>= fun a =>
      step a (.assign (.slot 36 4652) (.cast (.scalar .usize .u64) (.move (.slot 37 827)))) >>=
        fun b => step b (.dead 37) >>= some) = _
    rw [step,HayateRustUllbcRvalue.assign,HayateRustUllbcRvalue.evaluate,HayateRustUllbcMove.take,
      HayateRustUllbcHeap.operand,read_param st alive₀]
    change some (edit mid [(37,.bits x.width),(37,.vacant),(36,.bits (x.width % 2^64 % 2^64)),
      (37,.vacant)]) = some cur
    rw [Nat.mod_eq_of_lt st.width,Nat.mod_eq_of_lt st.width]
  have moved : moves method 21 mem = some (request method 21 [.bits x.width],m) := by
    rw [moves,body]
    rfl
  have ok : response codec p read s method 21 m [.bits x.width] =
      some (⟨wordArray x.width,[]⟩,s) := rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved ok (changed := m) rfl
  refine ⟨pos,?_,trivial⟩
  rw [pos,heap]
  exact Phase.width hash rfl rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcStackedDimensions
