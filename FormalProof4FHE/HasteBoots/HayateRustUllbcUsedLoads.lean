module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUsedRoots

@[expose] public section
/-!
# Mask, value vectors and return indices through a borrowed frame
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUsedLoads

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
variable {idx : Nat} {expected dg : Output}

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


open HayateRustUllbcRosterFrame (Entry Batch answerOf)
open HayateRustUllbcUsedServices (canonical)

open HayateRustUllbcUsedModel
variable {f : Backend} {x : Data} {e : Entry} {use : Bool} {js : List Nat}
    {as₀ bs : List Nat} {prior : Output}

open HayateRustUllbcUsedServices (scalar consistent)

theorem words (a : List Nat) : (a.map gold).map (value push) = a.map gold := by
  induction a with
  | nil => rfl
  | cons v a ih =>
    rw [List.map_cons,List.map_cons,ih]
    rfl

theorem vector_eq (a : List Nat) : value push (vector a) = vector a := by
  rw [vector,value,map_eq,words]

theorem mask (st : Stored f x base) (im : Mirror base mem) :
    (Address.slice x.mptr x.used.length).load mem = some (.array (x.used.map bit)) := by
  have h := im.load (.slice x.mask x.used.length)
  rw [st.mask,Option.map_some,value,map_eq,List.map_map] at h
  exact h

theorem values (st : Stored f x base) (im : Mirror base mem) :
    (Address.slice x.vptr x.rows.length).load mem = some (.array (x.rows.map vector)) := by
  have h := im.load (.slice x.vals x.rows.length)
  rw [st.rows,Option.map_some,value,map_eq,List.map_map] at h
  have same : value push ∘ vector = vector := funext vector_eq
  rw [same] at h
  exact h

theorem loaded_row (st : Stored f x base) (im : Mirror base mem) (hit : x.rows[n]? = some as₀) :
    (x.component n).load mem = some (vector as₀) := by
  rw [Data.component,Address.load,values st im]
  simp only [Option.bind_eq_bind,Option.bind_some,Datum.elements,List.getElem?_map,hit,
    Option.map_some]
  rfl

theorem borrowed (st : Stored f x base) (im : Mirror base mem) (hit : x.rows[n]? = some as₀) :
    HayateRustUllbcVectors.borrowed mem (x.component n) =
      some ⟨.pointer (x.component n) (some as₀.length),[]⟩ := by
  have h := loaded_row st im hit
  simp only [HayateRustUllbcVectors.borrowed,items,h,vector,Option.bind_eq_bind,Option.bind_some,
    List.length_map,ite_eq_left (st.fits n as₀ hit)]
  rfl

theorem read_row (st : Stored f x base) (im : Mirror base mem) (hit : x.rows[n]? = some as₀) :
    (Address.slice (x.component n) as₀.length).load mem = some (.array (as₀.map gold)) := by
  rw [Address.load,loaded_row st im hit]
  simp [vector,Datum.elements]

theorem canonical_words (vs : List Nat) :
    (vs.map gold).mapM scalar = some (vs.map canonical) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons,List.mapM_cons,ih]
    rfl

theorem compared (st : Stored f x base) (im : Mirror base mem)
    (lhs : x.rows[j]? = some as₀) (rhs : x.rows[n]? = some bs) :
    consistent mem [.pointer (x.component j) (some as₀.length),
      .pointer (x.component n) (some bs.length)] =
      some ⟨bit (decide (as₀.map canonical = bs.map canonical)),[]⟩ := by
  rw [consistent,read_row st im lhs,read_row st im rhs]
  simp only [Option.bind_eq_bind,Option.bind_some,canonical_words]
  rfl

theorem exported (slot : post (.localSlot 0) = packed js) :
    reply (method f) mem vs post = some ⟨packed js,[]⟩ := by
  rw [reply_iff,slot]
  refine ⟨?_,?_⟩
  · change (packed js).present = some (value push (packed js))
    simp only [packed,bits,value,map_eq,List.map_cons,List.map_nil,List.map_map]
    rfl
  cases f <;> exact .nil

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUsedLoads
