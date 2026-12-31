module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPlainAbsorb

@[expose] public section
/-!
# Show that drops of either serializer temporary preserve the hash state
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPlainDestructors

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
open HayateRustUllbcPlainFrame (method Frame Advanced Written Retry afterMoves marked)
open HayateRustUllbcFixedDestructors (vacant)
open HayateRustUllbcFixedDrops (Owned result_owned vector_owned)

theorem dropped {ty id : Nat} (ran : Ran codec full eval p orders read env cleanup fuel depth i j mem s r)
    (term : (raw i j).exit = .drop (.slot d ty) id k u)
    (body : (raw i j).body.foldlM step mem = some cur) (slot : cur (.localSlot d) = v) :
    r.pc = some k ∧ ∃ changes, cleanup id (vacant cur d) v = some changes ∧
      effects (vacant cur d) [v] changes = some r.heap :=
  HayateRustUllbcFixedDestructors.dropped
    (p := HayateRustUllbcNodeServices.install (HayateRustUllbcParameterServices.install codec p))
    ran term body slot

def stackDead (mem : Heap) :=
  edit mem [(14,.vacant),(13,.vacant),(16,.vacant),(15,.vacant),(12,.vacant),(11,.vacant)]

def vectorDead (mem : Heap) :=
  edit mem [(28,.vacant),(27,.vacant),(31,.vacant),(29,.vacant),(26,.vacant)]
theorem fallback (h : Written base a buf mem none data)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 9 mem s r) :
    Advanced base a buf read 9 r := by
  have term : (raw method 9).exit = .drop (.slot 4 77468) 3038 12 3 := rfl
  have body : (raw method 9).body.foldlM step mem = some mem := rfl
  obtain ⟨pc,_,_,eff⟩ := dropped ran term body h.four
  have safe := result_owned none
  refine ⟨?_,trivial⟩
  rw [pc]
  exact Frame.retry ⟨⟨safe.retains eff (h.vis.write _ _),(safe.keeps eff 1).trans h.one⟩,
    (safe.keeps eff 3).trans h.three⟩ h.got

theorem free_result (got : Captured buf msg)
    (three : mem (.localSlot 3) = owner .shake msg)
    (four : mem (.localSlot 4) = lengthResult (some n))
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 14 mem s r) :
    Advanced base a buf read 14 r := by
  have term : (raw method 14).exit = .drop (.slot 4 77468) 3038 16 3 := rfl
  have body : (raw method 14).body.foldlM step mem = some (stackDead mem) := rfl
  obtain ⟨pc,_,_,eff⟩ := dropped ran term body (v := lengthResult (some n)) four
  refine ⟨?_,trivial⟩
  rw [pc]
  exact Frame.freed got (((result_owned _).keeps eff 3).trans three)

theorem free_vector (got : Captured buf msg)
    (three : mem (.localSlot 3) = owner .shake msg)
    (vec : mem (.localSlot 20) = .vector (encode msg))
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 24 mem s r) :
    Advanced base a buf read 24 r := by
  have term : (raw method 24).exit = .drop (.slot 20 6361) 255 25 3 := rfl
  have body : (raw method 24).body.foldlM step mem = some (vectorDead mem) := rfl
  obtain ⟨pc,_,_,eff⟩ := dropped ran term body (v := .vector (encode msg)) vec
  refine ⟨?_,trivial⟩
  rw [pc]
  exact Frame.released got (((vector_owned _).keeps eff 3).trans three)
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPlainDestructors
