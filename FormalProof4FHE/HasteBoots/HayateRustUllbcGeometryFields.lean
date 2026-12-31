module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryReject

@[expose] public section
/-!
# Reading all four PCS references and the numeric configuration fields
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryFields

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


open HayateRustUllbcGeometryServices (dimensions dims validWidth defined short variablesFor
  ownedArray successDims badWidth enumerated someItem noItem pair)
open HayateRustUllbcGeometryFrame
variable {x : Input}
open HayateRustUllbcGeometryState

open HayateRustUllbcUniformReads (copied)

def roleField (k ty : Nat) : Place :=
  .field (.deref (.slot 1 26848) 18318) (.adt 308 none) k ty

theorem final_field (st : Stored x base) (alive : Live x base mem) (k ty : Nat)
    (get : x.refs[k]? = some v) (ok : v.present = some v) :
    HayateRustUllbcHeap.read mem (roleField k ty) = some v := by
  have p : HayateRustUllbcHeap.address mem (roleField k ty) =
      some (.field (address push x.key) (.adt 308 none) k) := by
    rw [← overwrite alive.key]
    rfl
  have h := alive.im.load x.key
  rw [st.object,Option.map_some] at h
  rw [HayateRustUllbcHeap.read,p,Option.bind_eq_bind,Option.bind_some,Address.load,h]
  change x.refs[k]?.bind Datum.present = _
  rw [get,Option.bind_some,ok]

theorem body72_0 (st : Stored x base) (alive : Live x base mem) :
    (raw method 0).body.foldlM step mem =
      some (edit mem [(0,.vacant),(10,.vacant),(28,.vacant),(36,.vacant),(59,.vacant),(64,.vacant),
    (65,.vacant),(66,.vacant),(67,.vacant),(68,.vacant),(69,.vacant),(70,.vacant),
    (71,.vacant),(72,.vacant),(73,.vacant),(3,.vacant),(4,.vacant),(64,x.ref 0),
    (4,x.ref 0)]) := by
  let m0 := edit mem [(0,.vacant),(10,.vacant),(28,.vacant),(36,.vacant),(59,.vacant),(64,.vacant),
    (65,.vacant),(66,.vacant),(67,.vacant),(68,.vacant),(69,.vacant),(70,.vacant),
    (71,.vacant),(72,.vacant),(73,.vacant),(3,.vacant),(4,.vacant)]
  have a0 : Live x base m0 :=
    ⟨HayateRustUllbcGroupFields.edited alive.im _,alive.key,alive.cfg⟩
  have c0 := copied (dst := 64) (ty := 7953) (v := x.ref 0) (c := false)
    (final_field st a0 0 7957 rfl rfl) rfl
  change (step m0 (.assign (.slot 64 7953) (.use (.copy (roleField 0 7957)) false)) >>=
    ((raw method 0).body.drop 18).foldlM step) = _
  rw [c0,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem body72_10 (st : Stored x base) (alive : Live x base mem) :
    ((raw method 10).body.take 17).foldlM step mem =
      some (edit mem [(6,.vacant),(14,.vacant),(15,.vacant),(16,.vacant),(17,.vacant),(18,.vacant),
    (19,.vacant),(19,x.ref 0),(20,.vacant),(65,x.ref 1),(20,x.ref 1),(21,.vacant),
    (66,x.ref 2),(21,x.ref 2),(22,.vacant),(67,x.ref 3),(22,x.ref 3)]) := by
  let m0 := edit mem [(6,.vacant),(14,.vacant),(15,.vacant),(16,.vacant),(17,.vacant),(18,.vacant),
    (19,.vacant)]
  have a0 : Live x base m0 :=
    ⟨HayateRustUllbcGroupFields.edited alive.im _,alive.key,alive.cfg⟩
  have c0 := copied (dst := 19) (ty := 7935) (v := x.ref 0) (c := true)
    (final_field st a0 0 7962 rfl rfl) rfl
  change (step m0 (.assign (.slot 19 7935) (.use (.copy (roleField 0 7962)) true)) >>=
    (((raw method 10).body.take 17).drop 8).foldlM step) = _
  rw [c0,Option.bind_eq_bind,Option.bind_some]
  let m1 := edit m0 [(19,x.ref 0),(20,.vacant)]
  have a1 : Live x base m1 :=
    ⟨HayateRustUllbcGroupFields.edited a0.im _,alive.key,alive.cfg⟩
  have c1 := copied (dst := 65) (ty := 7954) (v := x.ref 1) (c := false)
    (final_field st a1 1 7963 rfl rfl) rfl
  change (step m1 (.assign (.slot 65 7954) (.use (.copy (roleField 1 7963)) false)) >>=
    (((raw method 10).body.take 17).drop 10).foldlM step) = _
  rw [c1,Option.bind_eq_bind,Option.bind_some]
  let m2 := edit m1 [(65,x.ref 1),(20,x.ref 1),(21,.vacant)]
  have a2 : Live x base m2 :=
    ⟨HayateRustUllbcGroupFields.edited a1.im _,alive.key,alive.cfg⟩
  have c2 := copied (dst := 66) (ty := 7955) (v := x.ref 2) (c := false)
    (final_field st a2 2 18256 rfl rfl) rfl
  change (step m2 (.assign (.slot 66 7955) (.use (.copy (roleField 2 18256)) false)) >>=
    (((raw method 10).body.take 17).drop 13).foldlM step) = _
  rw [c2,Option.bind_eq_bind,Option.bind_some]
  let m3 := edit m2 [(66,x.ref 2),(21,x.ref 2),(22,.vacant)]
  have a3 : Live x base m3 :=
    ⟨HayateRustUllbcGroupFields.edited a2.im _,alive.key,alive.cfg⟩
  have c3 := copied (dst := 67) (ty := 7956) (v := x.ref 3) (c := false)
    (final_field st a3 3 19313 rfl rfl) rfl
  change (step m3 (.assign (.slot 67 7956) (.use (.copy (roleField 3 19313)) false)) >>=
    (((raw method 10).body.take 17).drop 16).foldlM step) = _
  rw [c3,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem load_matrix (st : Stored x base) (im : Mirror base mem) (lt : n < 4) :
    ∃ tail, (address push (x.rows n).param).load mem =
      some (.data 1 none (.bits (x.rows n).vars :: .bits (x.rows n).width :: tail)) := by
  obtain ⟨tail,row⟩ := st.matrix n lt
  have h := im.load (x.rows n).param
  rw [row,Option.map_some] at h
  simp only [value,map_eq,List.map_cons] at h
  exact ⟨_,h⟩

theorem load_width (st : Stored x base) (im : Mirror base mem) (lt : n < 4) :
    HayateRustUllbcGeometryServices.matrixField mem 1 [x.ref n] =
      some ⟨.bits (x.rows n).width,[]⟩ := by
  obtain ⟨_,row⟩ := load_matrix st im lt
  rw [Input.ref,HayateRustUllbcGeometryServices.matrixField,row]
  rfl

theorem load_count (st : Stored x base) (im : Mirror base mem) (lt : n < 4) :
    HayateRustUllbcGeometryServices.matrixField mem 0 [x.ref n] =
      some ⟨.bits (x.rows n).vars,[]⟩ := by
  obtain ⟨_,row⟩ := load_matrix st im lt
  rw [Input.ref,HayateRustUllbcGeometryServices.matrixField,row]
  rfl

theorem load_config (st : Stored x base) (im : Mirror base mem) :
    HayateRustUllbcGeometryServices.configVars mem [.pointer x.cfg none,.bits x.width] =
      variablesFor x.n x.lwe x.width := by
  obtain ⟨b,c,d,e,read⟩ := st.cfg
  have h := im.load x.config
  rw [read,Option.map_some] at h
  rw [Input.cfg,HayateRustUllbcGeometryServices.configVars,h]
  rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryFields
