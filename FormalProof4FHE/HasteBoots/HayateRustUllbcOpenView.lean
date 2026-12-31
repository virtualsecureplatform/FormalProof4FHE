module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcOpenPush

@[expose] public section
/-!
# Bind the exact digest vector to the query slice before authentication
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcOpenView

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
open HayateRustUllbcOpenFrame
variable {x : Packet} {f : Nat → Output}

structure ReadyPath (x : Packet) (base mem : Heap) (ds : List Output) : Prop
    extends Frame x base mem where
  leaves : mem (.localSlot 18) = buffer ds
  expected : mem (.localSlot 52) = .pointer (address push x.commitment) none
  depth : mem (.localSlot 53) = .bits x.height
  keys : mem (.localSlot 54) = .pointer (address push x.indices) (some x.ids.length)
  view : mem (.localSlot 56) = HayateRustUllbcFixedFrame.view 18 ds.length

def prefix₀ (x : Packet) (mem : Heap) :=
  edit (replace (replace mem (.localSlot 4) (.bits x.height))
    (.localSlot 3) (.pointer (address push x.commitment) none))
    [(48,.vacant),(47,.vacant),(46,.vacant),(51,.vacant),(52,.vacant),
    (52,.pointer (address push x.commitment) none),(53,.vacant),(53,.bits x.height),
    (54,.vacant)]

def end₀ (x : Packet) (mem : Heap) :=
  edit (prefix₀ x mem)
    [(54,.pointer (address push x.indices) (some x.ids.length)),
    (55,.vacant),(56,.vacant),(57,.vacant),(58,.vacant),
    (58,ptr 18),(57,ptr 18),(57,.vacant)]

theorem borrowed (fr : Cursor x base mem n ds) :
    moves method 28 mem = some (request method 28 [ptr 18],end₀ x mem) := by
  conv => lhs; rw [← overwrite fr.root,← overwrite fr.height]
  let src := Step.assign (.slot 54 73971)
    (.ref .shared (.deref (.slot 6 30711) 30708) (.copy (.metadata (.slot 6 30711) 827)))
  let tail := [Step.live 55,.live 56,.live 57,.live 58,
    .assign (.slot 58 73976) (.ref .shared (.slot 18 4687) (.lit (.unit) 1353)),
    .assign (.slot 57 73975) (.ref .shared (.deref (.slot 58 73976) 4687) (.lit (.unit) 1353))]
  change ((step (prefix₀ x mem) src >>= tail.foldlM step) >>=
    fun r => prepare r (site method 28)) = _
  have label : prefix₀ x mem (.localSlot 6) =
      .pointer (address push x.indices) (some x.ids.length) := fr.ids
  rw [show step (prefix₀ x mem) src = some
    (replace (prefix₀ x mem) (.localSlot 54) (.pointer (address push x.indices)
      (some x.ids.length))) from reborrow label]
  rfl

theorem leaves (ok : Stored x base) (fr : Cursor x base mem n ds)
    (len : ds.length = x.ids.length)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 28 mem s r) :
    ReadyPath x base r.heap ds ∧ r.pc = some 31 := by
  let m := end₀ x mem
  have read₀ : (rootAt 18).load m = some (buffer ds) := by
    change (mem (.localSlot 18)).present = _
    rw [fr.leaves]
    rfl
  have items₀ : items m (rootAt 18) = some (ds.map digest) := by
    rw [items,read₀]
    simp [buffer,len]
    exact ok.length
  have got : response codec p read s method 28 m [ptr 18] = some (⟨view 18 ds.length,[]⟩,s) := by
    change (HayateRustUllbcVectors.borrowed m (rootAt 18)).map _ = _
    rw [HayateRustUllbcVectors.borrowed,items₀]
    simp only [Option.bind_eq_bind,Option.bind_some,List.length_map]
    rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran (borrowed fr) got
    (changed := m) rfl
  rw [heap,pos]
  refine ⟨⟨⟨⟨?_,fr.ctx,fr.round,rfl,rfl,fr.width,fr.ids,fr.sent⟩,fr.some₀,fr.borrows⟩,
    fr.leaves,rfl,rfl,rfl,rfl⟩,rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcOpenView
