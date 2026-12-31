module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcKeySites

@[expose] public section
/-!
# Borrow the rotation and switching descriptors out of the verifier setup
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcKeyAdapter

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

open HayateRustUllbcGuardTail (later)
open HayateRustUllbcStackReturn (success_push)
open HayateRustUllbcWriteback (paths)
open HayateRustUllbcKeyServices (install)

/-- In the wrappers the second argument is the entire setup. In
    public_oracles the second argument is already a key descriptor. -/
def inner (f : Side) (x : Input) := {x with key := keyField f x.key}

def descend (f : Side) (x : Input) : Input :=
  ⟨address push x.param,address push (keyField f x.key),x.roots.map (value push),x.context,x.expected⟩

def Fixed (lib : Imports S) (cleanup : Dispose) (fuel : Nat) (f : Side) (x : Input) (base : Heap) :=
  ∀ {after d last state t}, Mirror base after →
    run (handler lib cleanup fuel d) cleanup (method f) fuel (some 0)
      (enter (method f) after (descend f x).args) state = some (last,t) →
    success (last (.localSlot 0)) = true →
    last (.localSlot 0) = packed f ((descend f x).batch f) ∧ x.expected = x.context

theorem sent (fr : Live x base mem)
    (called : AtCall (wrapper f) 0 mem req after) :
    req.values = (descend f x).args ∧ Mirror base after := by
  obtain ⟨cur,inv,l,u,body,term,packed⟩ := called
  change (raw (wrapper f) 0).body.foldlM step mem = some cur at body
  rw [← overwrite fr.param] at body
  have key : replace mem (.localSlot 1) x.shifted (.localSlot 2) = x.descriptor := fr.key
  rw [← overwrite key] at body
  cases f <;> cases body <;> cases term <;> cases packed <;> refine ⟨rfl,?_⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

theorem relocated_columns (f : Side) (x : Input) :
    (descend f x).values f = (inner f x).batch f := by
  simp only [Input.values,Input.batch,Input.keys,descend,inner,List.length_map]
  rfl

theorem pure {i : Nat} (ro : paths i = [])
    (rep : reply i mem vs post = some ans) :
    ans = ⟨ans.value,[]⟩ := by
  have empty := (reply_iff.mp rep).2
  rw [ro] at empty
  rcases ans with ⟨v,changes⟩
  cases empty
  rfl

theorem borrowed (fr : Live x base mem)
    (fixed : Fixed lib cleanup fuel f x base)
    (ran : block (handler lib cleanup fuel depth) cleanup (wrapper f) (raw (wrapper f) 0) mem s = some r)
    (future : later (wrapper f) r.pc r.heap) :
    r.pc = some 2 ∧ r.heap (.localSlot 3) = packed f ((inner f x).batch f) ∧
      x.expected = x.context := by
  obtain ⟨⟨req,m,d,last,ans,_,call₀,frame,_,write⟩,pos⟩ :=
    HayateRustUllbcOpenChild.DirectCall.child (k := method f) (l := 2)
      (by cases f <;> decide) (by cases f <;> rfl) (by cases f <;> rfl) ran
  obtain ⟨args,im⟩ := sent fr call₀
  have heap := write _ (pure (by cases f <;> rfl) frame.returned)
  have good : success (last (.localSlot 0)) = true := by
    rw [HayateRustUllbcStackReturn.result frame,success_push]
    rw [pos,heap] at future
    cases f <;> exact future
  obtain ⟨zero,eq⟩ := fixed im (d := d) (args ▸ frame.executed) good
  have same := Option.some.inj (frame.returned.symm.trans (exported zero))
  rw [heap,same,relocated_columns]
  cases f <;> exact ⟨pos,rfl,eq⟩

theorem returned (slot : post (.localSlot 0) = lifted ((inner f x).batch f)) :
    reply (wrapper f) mem vs post = some ⟨lifted ((inner f x).values f),[]⟩ := by
  rw [reply_iff,slot]
  refine ⟨?_,?_⟩
  · change (lifted _).present = some (value push (lifted _))
    simp only [lifted,Input.batch,Input.values,Input.keys,value,map_eq,List.map_cons,
      List.map_nil,shifted_columns]
    rfl
  cases f <;> exact .nil

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcKeyAdapter
