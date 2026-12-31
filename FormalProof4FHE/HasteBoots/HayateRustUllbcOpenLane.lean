module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcOpenSelect

@[expose] public section
/-!
# Recover the scalar index and the corresponding extension-field slice
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcOpenLane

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
variable {x : Packet} {f : Nat → List Datum → Output}

structure Lane (x : Packet) (base mem : Heap) (n : Nat) (ds : List Output) : Prop
    extends Cursor x base mem n ds where
  dest : mem (.localSlot 35) = ptr 18
  context : mem (.localSlot 37) = .pointer (address push x.context) none
  phase : mem (.localSlot 38) = .bits x.round

structure Checked (x : Packet) (base mem : Heap) (n : Nat) (ds : List Output) : Prop
    extends Lane x base mem n ds where
  sourceRow : mem (.localSlot 26) = .pointer (x.atRow n) none
  offset : mem (.localSlot 40) = .bits n

structure ReadyLeaf (x : Packet) (base mem : Heap) (n : Nat) (ds : List Output)
    (idx : Nat) (row : List Datum) : Prop extends Lane x base mem n ds where
  key : mem (.localSlot 39) = .bits idx
  data : mem (.localSlot 44) = .pointer (x.atRow n) (some row.length)

theorem bounds (fr : Cursor x base mem n ds)
    (picked : mem (.localSlot 26) = .pointer (x.atRow n) none)
    (ran : block h cleanup method (raw method 26) mem s = some r) :
    Checked x base r.heap n ds ∧ r.pc = some 29 := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  rw [← overwrite fr.ctx,← overwrite fr.round,← overwrite fr.index,← overwrite fr.ids] at body
  cases body
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  have term : (raw method 26).exit = .check (.move (.slot 42 2098)) true
      (.bounds (.move (.slot 48 827)) (.copy (.slot 47 827))) 29 15 := rfl
  rw [term] at go
  obtain ⟨pos,got⟩ := HayateRustUllbcExit.asserted go
  rw [HayateRustUllbcForwardFrames.pop_flag got]
  refine ⟨⟨⟨⟨⟨⟨?_,rfl,rfl,fr.root,fr.height,fr.width,rfl,fr.sent⟩,fr.some₀,fr.borrows⟩,rfl,fr.leaves⟩,rfl,rfl,rfl⟩,
    picked,rfl⟩,pos⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

def copyKey := Step.assign (.slot 39 827) (.use (.copy
  (.index (.deref (.slot 6 30711) 30708) (.copy 40 827) 827)) true)

theorem copy (ok : Stored x base) (fr : Checked x base mem n ds)
    (key : x.ids[n]? = some idx) :
    step mem copyKey = some (replace mem (.localSlot 39) (.bits idx)) := by
  let src := Place.index (.deref (.slot 6 30711) 30708) (.copy 40 827) 827
  have addr : HayateRustUllbcHeap.address mem src = some (.element x.words n) := by
    simp only [src,HayateRustUllbcHeap.address,Address.load,fr.ids,Datum.present,Datum.target,
      HayateRustUllbcHeap.position,fr.offset,Option.bind_eq_bind,Option.bind_some]
    rfl
  have taken : HayateRustUllbcHeap.read mem src = some (.bits idx) := by
    rw [HayateRustUllbcHeap.read,addr]
    exact HayateRustUllbcOpenLoads.key_load ok fr.im key
  unfold copyKey
  rw [step,HayateRustUllbcRvalue.assign,HayateRustUllbcRvalue.evaluate,
    HayateRustUllbcMove.take,HayateRustUllbcHeap.operand,taken]
  rfl

theorem ready (ok : Stored x base) (fr : Checked x base mem n ds)
    (key : x.ids[n]? = some idx) (hit : x.rows[n]? = some row)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 29 mem s r) :
    ReadyLeaf x base r.heap n ds idx row ∧ r.pc = some 32 := by
  let m := edit mem [(39,.bits idx),(43,.vacant),(44,.vacant),(45,.vacant)]
  let borrowed := Step.assign (.slot 45 60923)
    (.ref .shared (.deref (.slot 26 40228) 4637) (.lit (.unit) 1353))
  let out := replace (replace m (.localSlot 45) (.pointer (x.atRow n) none))
    (.localSlot 45) .vacant
  have moved : moves method 29 mem =
      some (request method 29 [.pointer (x.atRow n) none],out) := by
    have completed₀ : (raw method 29).body.foldlM step mem =
        some (replace m (.localSlot 45) (.pointer (x.atRow n) none)) := by
      change (step mem copyKey >>= fun q =>
        step (edit q [(43,.vacant),(44,.vacant),(45,.vacant)]) borrowed >>= some) = _
      rw [copy ok fr key,Option.bind_eq_bind,Option.bind_some]
      have label : m (.localSlot 26) = .pointer (x.atRow n) none := fr.sourceRow
      change (step m borrowed >>= some) = _
      rw [← overwrite label]
      rfl
    rw [moves,completed₀]
    rfl
  have im : Mirror base out := by
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl
  have read₀ : items out (x.atRow n) = some row := by
    rw [items,HayateRustUllbcOpenLoads.row_load ok im fr.some₀ hit]
    simp
    exact ok.widths row (List.mem_of_getElem? hit)
  have got : response codec p read s method 29 out [.pointer (x.atRow n) none] =
      some (⟨.pointer (x.atRow n) (some row.length),[]⟩,s) := by
    change (HayateRustUllbcVectors.borrowed out (x.atRow n)).map _ = _
    rw [HayateRustUllbcVectors.borrowed,read₀]
    rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved got (changed := out) rfl
  rw [heap,pos]
  refine ⟨⟨⟨⟨⟨⟨?_,fr.ctx,fr.round,fr.root,fr.height,fr.width,fr.ids,fr.sent⟩,fr.some₀,fr.borrows⟩,fr.index,fr.leaves⟩,fr.dest,fr.context,fr.phase⟩,rfl,rfl⟩,rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcOpenLane
