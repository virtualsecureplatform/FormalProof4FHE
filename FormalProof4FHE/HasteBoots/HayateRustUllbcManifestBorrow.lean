module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcManifestArray
public import FormalProof4FHE.HasteBoots.HayateRustUllbcManifestSuffix

@[expose] public section
/-!
# Pass the local array to the ordered parameter collector
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcManifestBorrow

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

open HayateRustUllbcManifestFrame
variable {x : Input}

open HayateRustUllbcManifestSuffix (prefix8)

def saveNine (x : Input) := [(7,x.ref 0),(8,x.ref 1),(9,x.ref 2),(10,x.ref 3),
    (11,x.ref 4),(12,x.ref 5),(13,x.ref 6),(16,x.ref 7),(19,x.ref 8)]

theorem restore (fr : Nine x base mem) : edit mem (saveNine x) = mem := by
  simp only [edit,saveNine,List.foldl_cons,List.foldl_nil]
  rw [overwrite fr.first₀,overwrite fr.second,overwrite fr.third,overwrite fr.fourth,
    overwrite fr.fifth,overwrite fr.sixth,overwrite fr.seventh,overwrite fr.eighth,overwrite fr.ninth]

theorem sent (st : Stored x base) (fr : Nine x base mem) (ix : mem (.localSlot 23) = .bits 3)
    (called : AtCall method 8 mem req after) :
    req.values = childArgs ∧ Prepared x base after := by
  obtain ⟨cur,inv,l,u,body,term,packed⟩ := called
  change (raw method 8).body.foldlM step mem = some cur at body
  rw [← List.take_append_drop 23 (raw method 8).body,List.foldlM_append,prefix8 st fr.toLive ix,
    Option.bind_eq_bind,Option.bind_some,← restore fr] at body
  cases body
  cases term
  cases packed
  refine ⟨rfl,⟨?_,rfl⟩⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem borrow_reply (val : post (.localSlot 0) = collected ds) :
    reply child mem vs post = some ⟨collected ds,[]⟩ := by
  rw [reply_iff,val]
  refine ⟨?_,.nil⟩
  change (collected ds).present = some (value push (collected ds))
  simp only [collected,vectorOf,value,map_eq,List.map_cons,List.map_nil,List.map_map]
  have same : value push ∘ digest = digest := funext fun d => relocated push d
  rw [same]
  rfl

theorem receive (st : Stored x base) (fr : Nine x base mem) (ix : mem (.localSlot 23) = .bits 3)
    (fixed : Child lib cleanup fuel x base ds)
    (ran : block (handler lib cleanup fuel depth) cleanup method (raw method 8) mem s = some r) :
    Advanced x base ds 8 r := by
  obtain ⟨⟨req,m,d,last,ans,_,call₀,frame,_,write⟩,pos⟩ :=
    HayateRustUllbcOpenChild.DirectCall.child (k := child) (l := 10)
      (by decide) rfl rfl ran
  obtain ⟨args,mid⟩ := sent st fr ix call₀
  have zero := fixed mid (d := d) (args ▸ frame.executed)
  have same := Option.some.inj (frame.returned.symm.trans (borrow_reply zero))
  refine ⟨pos,?_⟩
  rw [pos,write _ same]
  exact .received rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcManifestBorrow
