module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcManifestFrame

@[expose] public section
/-!
# Reading the direct, indexed and nested parameter references
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcManifestReads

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

open HayateRustUllbcRvalue (assign evaluate ascribe)
open HayateRustUllbcMove (take)

def fieldAt (k ty : Nat) : Place := .field (.deref (.slot 1 7988) 3236) (.adt 48 none) k ty

def nestedAt (k ty : Nat) : Place := .field (fieldAt 8 5587) (.adt 116 none) k ty

def indexedAt (i ty elt : Nat) : Place := .index (fieldAt 6 ty) (.copy i 827) elt

theorem outer (alive : Live x base mem) (k ty : Nat)
    (get : (Address.field (address push x.key) (.adt 48 none) k).load mem = some v) :
    HayateRustUllbcHeap.read mem (fieldAt k ty) = some v := by
  have p : HayateRustUllbcHeap.address mem (fieldAt k ty) =
      some (.field (address push x.key) (.adt 48 none) k) := by
    rw [← overwrite alive.arg]
    rfl
  rw [HayateRustUllbcHeap.read,p,Option.bind_eq_bind,Option.bind_some,get]

theorem mirror_field (st : Stored x base) (alive : Live x base mem) (k ty : Nat)
    (get : ((layout x.ref).fields (.adt 48 none)).bind
      (fun vs => vs[k]?.bind Datum.present) = some v) :
    HayateRustUllbcHeap.read mem (fieldAt k ty) = some v := by
  apply outer alive
  rw [Address.load,object_load st alive]
  exact get

theorem group_field (st : Stored x base) (alive : Live x base mem) (k ty : Nat)
    (get : [x.ref 11,x.ref 12,x.ref 13,x.ref 14,x.ref 15,x.ref 16][k]? = some v)
    (ok : v.present = some v) :
    HayateRustUllbcHeap.read mem (nestedAt k ty) = some v := by
  have p : HayateRustUllbcHeap.address mem (nestedAt k ty) =
      some (.field (.field (address push x.key) (.adt 48 none) 8) (.adt 116 none) k) := by
    rw [← overwrite alive.arg]
    rfl
  rw [HayateRustUllbcHeap.read,p,Option.bind_eq_bind,Option.bind_some,Address.load,Address.load,
    object_load st alive]
  change [x.ref 11,x.ref 12,x.ref 13,x.ref 14,x.ref 15,x.ref 16][k]?.bind Datum.present = _
  rw [get,Option.bind_some,ok]

theorem array_field (st : Stored x base) (alive : Live x base mem) (ty elt : Nat)
    (ix : mem (.localSlot i) = .bits k)
    (get : [x.ref 6,x.ref 7,x.ref 8,x.ref 9][k]? = some v) (ok : v.present = some v) :
    HayateRustUllbcHeap.read mem (indexedAt i ty elt) = some v := by
  have p : HayateRustUllbcHeap.address mem (indexedAt i ty elt) =
      some (.element (.field (address push x.key) (.adt 48 none) 6) k) := by
    have index : HayateRustUllbcHeap.position mem (.copy i 827) = some k := by
      rw [HayateRustUllbcHeap.position,ix]
      rfl
    rw [indexedAt,HayateRustUllbcHeap.address,index]
    have ptr₀ : HayateRustUllbcHeap.address mem (fieldAt 6 ty) =
        some (.field (address push x.key) (.adt 48 none) 6) := by
      rw [← overwrite alive.arg]
      rfl
    rw [ptr₀]
    rfl
  rw [HayateRustUllbcHeap.read,p,Option.bind_eq_bind,Option.bind_some,Address.load,Address.load,
    object_load st alive]
  change [x.ref 6,x.ref 7,x.ref 8,x.ref 9][k]?.bind Datum.present = _
  rw [get,Option.bind_some,ok]

theorem copied {p₀ : Place} {dst ty : Nat} (hit : HayateRustUllbcHeap.read mem p₀ = some v)
    (cast : ascribe ty (.use (.copy p₀) false) v = some v) :
    step mem (.assign (.slot dst ty) (.use (.copy p₀) false)) =
      some (replace mem (.localSlot dst) v) := by
  have taken : take mem (.copy p₀) = some (v,mem) := by
    change (HayateRustUllbcHeap.read mem p₀).bind (fun x => some (x,mem)) = _
    rw [hit]
    rfl
  rw [step,assign,evaluate,taken]
  simp only [Option.bind_eq_bind,Option.bind_some,Place.ty,cast]
  rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcManifestReads
