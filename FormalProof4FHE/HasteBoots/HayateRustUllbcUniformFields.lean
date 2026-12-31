module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUniformReads

@[expose] public section
/-!
# Copying profile references at the translated operand positions
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUniformFields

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

open HayateRustUllbcManifestReads (fieldAt indexedAt mirror_field array_field)
open HayateRustUllbcUniformReads

theorem body58_0 (st : Stored .role0 x base) (alive : LiveFrame x base mem) :
    (raw (method .role0) 0).body.foldlM step mem =
      some (edit mem [(0,.vacant),(7,.vacant),(20,.vacant),(23,.vacant),(26,.vacant),(29,.vacant),
    (34,.vacant),(43,.vacant),(52,.vacant),(53,.vacant),(54,.vacant),(55,.vacant),
    (56,.vacant),(57,.vacant),(58,.vacant),(59,.vacant),(60,.vacant),(61,.vacant),
    (62,.vacant),(63,.vacant),(64,.vacant),(65,.vacant),(66,.vacant),(67,.vacant),
    (68,.vacant),(61,.bits 0),(2,.vacant),(3,.vacant),(4,.vacant),(5,.vacant),
    (6,.vacant),(52,x.ref 0),(6,x.ref 0)]) := by
  let m0 := edit mem [(0,.vacant),(7,.vacant),(20,.vacant),(23,.vacant),(26,.vacant),(29,.vacant),
    (34,.vacant),(43,.vacant),(52,.vacant),(53,.vacant),(54,.vacant),(55,.vacant),
    (56,.vacant),(57,.vacant),(58,.vacant),(59,.vacant),(60,.vacant),(61,.vacant),
    (62,.vacant),(63,.vacant),(64,.vacant),(65,.vacant),(66,.vacant),(67,.vacant),
    (68,.vacant),(61,.bits 0),(2,.vacant),(3,.vacant),(4,.vacant),(5,.vacant),
    (6,.vacant)]
  have a0 : LiveFrame x base m0 :=
    ⟨HayateRustUllbcGroupFields.edited alive.im _,alive.arg⟩
  have c0 := copied (dst := 52) (ty := 7954) (v := x.ref 0) (c := false)
    (mirror_field (x := x.toInput) st a0 0 7963 rfl) rfl
  change (step m0 (.assign (.slot 52 7954) (.use (.copy (fieldAt 0 7963)) false)) >>=
    ((raw (method .role0) 0).body.drop 32).foldlM step) = _
  rw [c0,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem body77_0 (st : Stored .role2 x base) (alive : LiveFrame x base mem) :
    (raw (method .role2) 0).body.foldlM step mem =
      some (edit mem [(0,.vacant),(7,.vacant),(21,.vacant),(30,.vacant),(39,.vacant),(40,.vacant),
    (41,.vacant),(42,.vacant),(43,.vacant),(44,.vacant),(45,.vacant),(46,.vacant),
    (47,.vacant),(48,.vacant),(49,.vacant),(50,.vacant),(43,.bits 0),(2,.vacant),
    (3,.vacant),(4,.vacant),(5,.vacant),(6,.vacant),(39,x.ref 0),(6,x.ref 0)]) := by
  let m0 := edit mem [(0,.vacant),(7,.vacant),(21,.vacant),(30,.vacant),(39,.vacant),(40,.vacant),
    (41,.vacant),(42,.vacant),(43,.vacant),(44,.vacant),(45,.vacant),(46,.vacant),
    (47,.vacant),(48,.vacant),(49,.vacant),(50,.vacant),(43,.bits 0),(2,.vacant),
    (3,.vacant),(4,.vacant),(5,.vacant),(6,.vacant)]
  have a0 : LiveFrame x base m0 :=
    ⟨HayateRustUllbcGroupFields.edited alive.im _,alive.arg⟩
  have c0 := copied (dst := 39) (ty := 7949) (v := x.ref 0) (c := false)
    (final_field st a0 0 7953 rfl rfl) rfl
  change (step m0 (.assign (.slot 39 7949) (.use (.copy (roleField 0 7953)) false)) >>=
    ((raw (method .role2) 0).body.drop 23).foldlM step) = _
  rw [c0,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem body58_9 (st : Stored .role0 x base) (alive : LiveFrame x base mem) :
    (raw (method .role0) 9).body.foldlM step mem =
      some (edit mem [(3,.vacant),(11,.vacant),(12,.vacant),(13,.vacant),(13,x.ref 1),(14,.vacant),
    (53,x.ref 2),(14,x.ref 2),(15,.vacant),(54,x.ref 3),(15,x.ref 3),(16,.vacant),
    (55,x.ref 4),(16,x.ref 4),(17,.vacant),(56,x.ref 10),(17,x.ref 10),
    (18,.vacant),(19,.vacant),(19,.bits 0),(20,.bits 1)]) := by
  let m0 := edit mem [(3,.vacant),(11,.vacant),(12,.vacant),(13,.vacant)]
  have a0 : LiveFrame x base m0 :=
    ⟨HayateRustUllbcGroupFields.edited alive.im _,alive.arg⟩
  have c0 := copied (dst := 13) (ty := 7932) (v := x.ref 1) (c := true)
    (mirror_field (x := x.toInput) st a0 1 18762 rfl) rfl
  change (step m0 (.assign (.slot 13 7932) (.use (.copy (fieldAt 1 18762)) true)) >>=
    ((raw (method .role0) 9).body.drop 5).foldlM step) = _
  rw [c0,Option.bind_eq_bind,Option.bind_some]
  let m1 := edit m0 [(13,x.ref 1),(14,.vacant)]
  have a1 : LiveFrame x base m1 :=
    ⟨HayateRustUllbcGroupFields.edited a0.im _,alive.arg⟩
  have c1 := copied (dst := 53) (ty := 7955) (v := x.ref 2) (c := false)
    (mirror_field (x := x.toInput) st a1 2 18763 rfl) rfl
  change (step m1 (.assign (.slot 53 7955) (.use (.copy (fieldAt 2 18763)) false)) >>=
    ((raw (method .role0) 9).body.drop 7).foldlM step) = _
  rw [c1,Option.bind_eq_bind,Option.bind_some]
  let m2 := edit m1 [(53,x.ref 2),(14,x.ref 2),(15,.vacant)]
  have a2 : LiveFrame x base m2 :=
    ⟨HayateRustUllbcGroupFields.edited a1.im _,alive.arg⟩
  have c2 := copied (dst := 54) (ty := 7956) (v := x.ref 3) (c := false)
    (mirror_field (x := x.toInput) st a2 3 18265 rfl) rfl
  change (step m2 (.assign (.slot 54 7956) (.use (.copy (fieldAt 3 18265)) false)) >>=
    ((raw (method .role0) 9).body.drop 10).foldlM step) = _
  rw [c2,Option.bind_eq_bind,Option.bind_some]
  let m3 := edit m2 [(54,x.ref 3),(15,x.ref 3),(16,.vacant)]
  have a3 : LiveFrame x base m3 :=
    ⟨HayateRustUllbcGroupFields.edited a2.im _,alive.arg⟩
  have c3 := copied (dst := 55) (ty := 7957) (v := x.ref 4) (c := false)
    (mirror_field (x := x.toInput) st a3 4 18266 rfl) rfl
  change (step m3 (.assign (.slot 55 7957) (.use (.copy (fieldAt 4 18266)) false)) >>=
    ((raw (method .role0) 9).body.drop 13).foldlM step) = _
  rw [c3,Option.bind_eq_bind,Option.bind_some]
  let m4 := edit m3 [(55,x.ref 4),(16,x.ref 4),(17,.vacant)]
  have a4 : LiveFrame x base m4 :=
    ⟨HayateRustUllbcGroupFields.edited a3.im _,alive.arg⟩
  have c4 := copied (dst := 56) (ty := 7958) (v := x.ref 10) (c := false)
    (mirror_field (x := x.toInput) st a4 7 18267 rfl) rfl
  change (step m4 (.assign (.slot 56 7958) (.use (.copy (fieldAt 7 18267)) false)) >>=
    ((raw (method .role0) 9).body.drop 16).foldlM step) = _
  rw [c4,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem body77_9 (st : Stored .role2 x base) (alive : LiveFrame x base mem) :
    ((raw (method .role2) 9).body.take 14).foldlM step mem =
      some (edit mem [(3,.vacant),(11,.vacant),(12,.vacant),(13,.vacant),(13,x.ref 1),(14,.vacant),
    (40,x.ref 2),(14,x.ref 2),(15,.vacant),(41,x.ref 3),(15,x.ref 3),(16,.vacant),
    (42,x.ref 4),(16,x.ref 4)]) := by
  let m0 := edit mem [(3,.vacant),(11,.vacant),(12,.vacant),(13,.vacant)]
  have a0 : LiveFrame x base m0 :=
    ⟨HayateRustUllbcGroupFields.edited alive.im _,alive.arg⟩
  have c0 := copied (dst := 13) (ty := 7932) (v := x.ref 1) (c := true)
    (final_field st a0 1 7956 rfl rfl) rfl
  change (step m0 (.assign (.slot 13 7932) (.use (.copy (roleField 1 7956)) true)) >>=
    (((raw (method .role2) 9).body.take 14).drop 5).foldlM step) = _
  rw [c0,Option.bind_eq_bind,Option.bind_some]
  let m1 := edit m0 [(13,x.ref 1),(14,.vacant)]
  have a1 : LiveFrame x base m1 :=
    ⟨HayateRustUllbcGroupFields.edited a0.im _,alive.arg⟩
  have c1 := copied (dst := 40) (ty := 7950) (v := x.ref 2) (c := false)
    (final_field st a1 2 7957 rfl rfl) rfl
  change (step m1 (.assign (.slot 40 7950) (.use (.copy (roleField 2 7957)) false)) >>=
    (((raw (method .role2) 9).body.take 14).drop 7).foldlM step) = _
  rw [c1,Option.bind_eq_bind,Option.bind_some]
  let m2 := edit m1 [(40,x.ref 2),(14,x.ref 2),(15,.vacant)]
  have a2 : LiveFrame x base m2 :=
    ⟨HayateRustUllbcGroupFields.edited a1.im _,alive.arg⟩
  have c2 := copied (dst := 41) (ty := 7951) (v := x.ref 3) (c := false)
    (final_field st a2 3 7958 rfl rfl) rfl
  change (step m2 (.assign (.slot 41 7951) (.use (.copy (roleField 3 7958)) false)) >>=
    (((raw (method .role2) 9).body.take 14).drop 10).foldlM step) = _
  rw [c2,Option.bind_eq_bind,Option.bind_some]
  let m3 := edit m2 [(41,x.ref 3),(15,x.ref 3),(16,.vacant)]
  have a3 : LiveFrame x base m3 :=
    ⟨HayateRustUllbcGroupFields.edited a2.im _,alive.arg⟩
  have c3 := copied (dst := 42) (ty := 7952) (v := x.ref 4) (c := false)
    (final_field st a3 4 7959 rfl rfl) rfl
  change (step m3 (.assign (.slot 42 7952) (.use (.copy (roleField 4 7959)) false)) >>=
    (((raw (method .role2) 9).body.take 14).drop 13).foldlM step) = _
  rw [c3,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem body58_13 (st : Stored .role0 x base) (alive : LiveFrame x base mem)
    (ix : mem (.localSlot 19) = .bits 0) :
    (raw (method .role0) 13).body.foldlM step mem =
      some (edit mem [(57,x.ref 6),(18,x.ref 6),(21,.vacant),(22,.vacant),(22,.bits 1),(23,.bits 1)]) := by
  have c0 := copied (dst := 57) (ty := 7959) (v := x.ref 6) (c := false)
    (array_field (x := x.toInput) st alive 109380 18767 ix rfl rfl) rfl
  change (step mem (.assign (.slot 57 7959) (.use (.copy (indexedAt 19 109380 18767)) false)) >>=
    ((raw (method .role0) 13).body.drop 1).foldlM step) = _
  rw [c0,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem body58_16 (st : Stored .role0 x base) (alive : LiveFrame x base mem)
    (ix : mem (.localSlot 22) = .bits 1) :
    (raw (method .role0) 16).body.foldlM step mem =
      some (edit mem [(58,x.ref 7),(21,x.ref 7),(24,.vacant),(25,.vacant),(25,.bits 2),(26,.bits 1)]) := by
  have c0 := copied (dst := 58) (ty := 7960) (v := x.ref 7) (c := false)
    (array_field (x := x.toInput) st alive 109381 18769 ix rfl rfl) rfl
  change (step mem (.assign (.slot 58 7960) (.use (.copy (indexedAt 22 109381 18769)) false)) >>=
    ((raw (method .role0) 16).body.drop 1).foldlM step) = _
  rw [c0,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem body58_19 (st : Stored .role0 x base) (alive : LiveFrame x base mem)
    (ix : mem (.localSlot 25) = .bits 2) :
    (raw (method .role0) 19).body.foldlM step mem =
      some (edit mem [(59,x.ref 8),(24,x.ref 8),(27,.vacant),(28,.vacant),(28,.bits 3),(29,.bits 1)]) := by
  have c0 := copied (dst := 59) (ty := 7961) (v := x.ref 8) (c := false)
    (array_field (x := x.toInput) st alive 109382 18772 ix rfl rfl) rfl
  change (step mem (.assign (.slot 59 7961) (.use (.copy (indexedAt 25 109382 18772)) false)) >>=
    ((raw (method .role0) 19).body.drop 1).foldlM step) = _
  rw [c0,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem body58_21 (st : Stored .role0 x base) (alive : LiveFrame x base mem)
    (ix : mem (.localSlot 28) = .bits 3) :
    ((raw (method .role0) 21).body.take 2).foldlM step mem =
      some (edit mem [(60,x.ref 9),(27,x.ref 9)]) := by
  have c0 := copied (dst := 60) (ty := 7962) (v := x.ref 9) (c := false)
    (array_field (x := x.toInput) st alive 109383 18775 ix rfl rfl) rfl
  change (step mem (.assign (.slot 60 7962) (.use (.copy (indexedAt 28 109383 18775)) false)) >>=
    (((raw (method .role0) 21).body.take 2).drop 1).foldlM step) = _
  rw [c0,Option.bind_eq_bind,Option.bind_some]
  rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUniformFields
