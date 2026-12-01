module
public import FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling
public import FormalProof4FHE.HasteBoots.NativePrimeIndexExtension
public import FormalProof4FHE.HasteBoots.CheckedPcsMetadataSize
public import FormalProof4FHE.HasteBoots.NativeRootInputView
import all Init.Data.String.Defs
@[expose] public section

/-! Actual NTT binding, checked folded rows and successful field collection
preserve valid transcript ancestry. Bounds follow native shape checks and
original small dimensions, with no serialized-proof domain premise. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension
open NativeGoldNttRelationWire (Shape Proof)
open NativeGoldNttRelationSampling (Compression Prepared Trace Result)
open NativeGoldBlockCode (Tables Stored)
open NativeSharedLookupParent (Oracle)
open NativeTranscript (Transcript utf8)
open NativeTranscriptExtension (Extends)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

theorem payload_length (shape : Shape) (root : NativeGoldSolinas.Word)
    (contexts : NativeRootMessage.Digest × NativeRootMessage.Digest) (co ev : Oracle Stored) :
    (NativeGoldNttRelationWire.payload shape root contexts co ev).length ≤ 330 := by
  have modulus : (NativeByteCodec.bytes.encode NativeBrakedownContext.modulus).length ≤ 30 := by decide +kernel
  have polynomial := NativeUsizeMessage.encode_length shape.polynomialSize
  have width := NativeUsizeMessage.encode_length shape.width
  have number := NativeUsizeMessage.encode_length shape.numPolynomials
  have word := NativeUsizeMessage.encode_length (NativeGoldSolinas.raw root)
  unfold NativeGoldNttRelationWire.payload
  rw [NativeGoldNttRelationWire.shape_encode]
  simp only [List.length_append,List.length_ofFn,NativeFieldWire.gold]
  omega

private theorem binding_frame (tables : Tables) (parent : Transcript) (shape : Shape) (co ev : Oracle Stored)
    (world : World) (bound : NativeGoldNttRelationWire.Bound)
    (executed : (run (NativeGoldNttRelationWire.binding tables parent shape co ev) world).run.1 = some bound) :
    bound.parent = NativeTranscript.absorb parent 1 (utf8 "packed tensor NTT v2")
      (NativeGoldNttRelationWire.payload shape bound.root bound.contexts co ev) ∧
      TranscriptFrame.Valid ⟨1, utf8 "packed tensor NTT v2",
        NativeGoldNttRelationWire.payload shape bound.root bound.contexts co ev⟩ := by
  have original := NativeGoldNttRelationWire.binding_origin tables parent shape co ev world bound executed
  refine ⟨original.2.2.2.2.2, ?_⟩
  constructor
  · change (utf8 "packed tensor NTT v2").length < TranscriptFrame.lengthLimit
    decide +kernel
  · exact lt_of_le_of_lt (payload_length shape bound.root bound.contexts co ev) (by decide +kernel : 330 < TranscriptFrame.lengthLimit)

theorem binding (tables : Tables) (parent : Transcript) (shape : Shape) (co ev : Oracle Stored)
    (world : World) (bound : NativeGoldNttRelationWire.Bound)
    (executed : (run (NativeGoldNttRelationWire.binding tables parent shape co ev) world).run.1 = some bound) :
    Extends parent bound.parent := by
  obtain ⟨same, valid⟩ := binding_frame tables parent shape co ev world bound executed
  rw [same]
  exact NativeTranscriptExtension.absorb parent 1 _ _ valid

/-- The actual Goldilocks binding tuple gives both original source pairs
to the same root view used for BabyBear. -/
theorem binding_frame_sources (shape : Shape) (root : NativeGoldSolinas.Word)
    (contexts : NativeRootMessage.Digest × NativeRootMessage.Digest) (co ev : Oracle Stored) :
    NativeRootInputView.frameSources ⟨1, utf8 "packed tensor NTT v2",
      NativeGoldNttRelationWire.payload shape root contexts co ev⟩ =
      some [(contexts.1, co.root), (contexts.2, ev.root)] := by
  unfold NativeGoldNttRelationWire.payload
  rw [NativeGoldNttRelationWire.shape_encode]
  simp only [List.append_assoc]
  exact NativeRootInputView.nttBinding_complete
    (NativeBrakedownContext.modulus, shape.polynomialSize, shape.width, shape.numPolynomials,
      NativeGoldSolinas.raw root, contexts.1, contexts.2, co.root, ev.root)

theorem table_length (rows : NativeLookupRequestWire.Table)
    (width : rows.val.length ≤ 4) (sizes : ∀ row ∈ rows.val, row.val.length ≤ 1024) :
    (NativeLookupRequestWire.tableCodec.encode rows).length ≤ 36909 := by
  have body := CheckedPcsMetadataSize.flatMap_length_le NativeLookupRequestWire.rowCodec.encode rows.val 9225 (by
    intro row member
    have length := CheckedPcsMetadataSize.row_length row
    have size := sizes row member
    omega)
  have total := Nat.mul_le_mul_left 9225 width
  have header := NativeUsizeMessage.encode_length (⟨rows.val.length,rows.property⟩ : NativeUsizeMessage.Usize)
  change (NativeUsizeMessage.encode ⟨rows.val.length,rows.property⟩ ++ rows.val.flatMap NativeLookupRequestWire.rowCodec.encode).length ≤ _
  rw [List.length_append]
  omega

private theorem folded_frame (shape : Shape) (proof : Proof)
    (checked : NativeGoldNttRelationData.dimensions shape proof = true)
    (width : shape.width.val ≤ 4) (polynomial : shape.polynomialSize.val ≤ 1024) :
    TranscriptFrame.Valid ⟨1, utf8 "packed NTT folded polynomials",
      NativeLookupRequestWire.tableCodec.encode proof.coefficients ++ NativeLookupRequestWire.tableCodec.encode proof.evaluations⟩ := by
  have dimensions : (proof.coefficients.val.length = shape.width.val ∧ proof.evaluations.val.length = shape.width.val) ∧
      ∀ row ∈ proof.coefficients.val++proof.evaluations.val, row.val.length = shape.polynomialSize.val := by
    simpa only [NativeGoldNttRelationData.dimensions,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using checked
  have co := table_length proof.coefficients (dimensions.1.1.le.trans width) (by
    intro row member
    exact (dimensions.2 row (List.mem_append.mpr (Or.inl member))).le.trans polynomial)
  have ev := table_length proof.evaluations (dimensions.1.2.le.trans width) (by
    intro row member
    exact (dimensions.2 row (List.mem_append.mpr (Or.inr member))).le.trans polynomial)
  constructor
  · change (utf8 "packed NTT folded polynomials").length < TranscriptFrame.lengthLimit
    decide +kernel
  · apply lt_of_le_of_lt (show _ ≤ 73818 from ?_) (by decide +kernel : 73818 < TranscriptFrame.lengthLimit)
    simp only [List.length_append]
    omega

theorem folded (parent : Transcript) (shape : Shape) (proof : Proof)
    (checked : NativeGoldNttRelationData.dimensions shape proof = true)
    (width : shape.width.val ≤ 4) (polynomial : shape.polynomialSize.val ≤ 1024) :
    Extends parent (NativeGoldNttRelationWire.folded parent proof) :=
  NativeTranscriptExtension.absorb parent 1 _ _ (folded_frame shape proof checked width polynomial)

private theorem compression_using {shape : Shape} {fuel : ℕ} {world : World} {count : ℕ} {before : Compression}
    {result : Result} {log : List NativeTranscript.Observation}
    (trace : Trace shape fuel world count before result log)
    (relation : Transcript → Transcript → Prop)
    (refl : ∀ state, relation state state)
    (trans : ∀ {first middle last}, relation first middle → relation middle last → relation first last)
    (collect : ∀ parent state next,
      (run (NativePrimeRequest.request NativeFields.goldilocksModulus fuel parent .vector
        (utf8 "packed NTT coefficient compression") shape.width) world).run.1 = .finished state next →
      relation parent next) :
    ∀ after, result = .done after → relation before.parent after.parent := by
  induction trace with
  | done before => intro after same; cases same; exact refl _
  | stopped remaining before status log executed result stopped =>
    intro after done
    cases computed : NativeGoldNttRelationSampling.step before
      (NativeGoldNttRelationSampling.compressionRequest shape before.parent) status <;> simp_all
  | passed remaining before next status log later result executed advanced tail ih =>
    intro after done
    obtain ⟨state,parent,pair,statusAt,_,same⟩ := NativeGoldNttRelationSampling.step_spec before next _ status advanced
    have collected := (congrArg Prod.fst executed).trans statusAt
    have extended := collect before.parent state parent collected
    have first : relation before.parent next.parent := by rw [same]; exact extended
    exact trans first (ih after done)

theorem compression_trace {shape : Shape} {fuel : ℕ} {world : World} {count : ℕ} {before : Compression}
    {result : Result} {log : List NativeTranscript.Observation}
    (trace : Trace shape fuel world count before result log) :
    ∀ after, result = .done after → Extends before.parent after.parent :=
  compression_using trace Extends Extends.refl Extends.trans (fun parent state next collected =>
    NativePrimeIndexExtension.prime_finished NativeFields.goldilocksModulus fuel parent .vector
      (utf8 "packed NTT coefficient compression") shape.width world (by decide +kernel) state next collected)

theorem compression (shape : Shape) (fuel count : ℕ) (before : Compression) (world : World) (after : Compression)
    (executed : (run (NativeGoldNttRelationSampling.compress shape fuel count before) world).run.1 = .done after) :
    Extends before.parent after.parent :=
  compression_trace (NativeGoldNttRelationSampling.compress_trace shape fuel count before world) after executed

theorem prepared (tables : Tables) (parent : Transcript) (shape : Shape) (co ev : Oracle Stored) (proof : Proof)
    (fuel : ℕ) (world : World) (work : Prepared)
    (executed : (run (NativeGoldNttRelationSampling.program tables parent shape co ev proof fuel) world).run.1 = .prepared work)
    (width : shape.width.val ≤ 4) (polynomial : shape.polynomialSize.val ≤ 1024) :
    Extends parent work.compression.parent := by
  have original := NativeGoldNttRelationSampling.program_origin tables parent shape co ev proof fuel world work executed
  have bound := binding tables parent shape co ev world work.bound original.1
  have request := NativeGoldNttRelationSampling.rowRequest_spec shape work.bound work.rows.request original.2.1
  have label : work.rows.request.label.length < TranscriptFrame.lengthLimit := by
    rw [request.2.1]
    decide +kernel
  have rows := NativePrimeIndexExtension.prime_finished NativeFields.goldilocksModulus fuel work.rows.request.before .vector
    work.rows.request.label work.rows.request.count world label work.rows.state work.rows.after original.2.2.1
  rw [request.1] at rows
  have checked := (NativeGoldNttRelationData.check_spec tables shape proof original.2.2.2.2.1).1
  have payload := folded work.rows.after shape proof checked width polynomial
  have compressed := compression shape fuel (NativeGoldNttRelationWire.coefficientVariables shape)
    ⟨NativeGoldNttRelationWire.folded work.rows.after proof,[]⟩ world work.compression original.2.2.2.2.2.1
  exact bound.trans (rows.trans (payload.trans compressed))

open NativeTranscriptFraming (AvoidingExtension)

def Marker (marker : TranscriptFrame.Frame) : Prop :=
  marker.kind = 1 ∧ ∀ label ∈ [utf8 "packed tensor NTT v2", utf8 "packed NTT folded polynomials",
    utf8 "typed request kind", utf8 "field challenge kind"], marker.label ≠ label

theorem prepared_avoiding (tables : Tables) (parent : Transcript) (shape : Shape) (co ev : Oracle Stored) (proof : Proof)
    (fuel : ℕ) (world : World) (work : Prepared)
    (executed : (run (NativeGoldNttRelationSampling.program tables parent shape co ev proof fuel) world).run.1 = .prepared work)
    (width : shape.width.val ≤ 4) (polynomial : shape.polynomialSize.val ≤ 1024)
    (marker : TranscriptFrame.Frame) (safe : Marker marker) :
    AvoidingExtension marker parent work.compression.parent := by
  have original := NativeGoldNttRelationSampling.program_origin tables parent shape co ev proof fuel world work executed
  obtain ⟨boundAt, boundValid⟩ := binding_frame tables parent shape co ev world work.bound original.1
  have bound : AvoidingExtension marker parent work.bound.parent := by
    rw [boundAt]
    exact AvoidingExtension.absorb marker parent ⟨1, utf8 "packed tensor NTT v2", _⟩ boundValid
      (fun same => safe.2 _ (by simp) (congrArg (·.label) same))
  have collect := fun parent label count fits state next finished =>
    NativePrimeIndexExtension.prime_finished_avoiding marker NativeFields.goldilocksModulus fuel parent .vector
      label count world fits (safe.2 _ (by simp)) (safe.2 _ (by simp))
      (by rw [safe.1]; decide) (by rw [safe.1]; decide) state next finished
  have request := NativeGoldNttRelationSampling.rowRequest_spec shape work.bound work.rows.request original.2.1
  have label : work.rows.request.label.length < TranscriptFrame.lengthLimit := by
    rw [request.2.1]
    decide +kernel
  have rows := collect work.rows.request.before work.rows.request.label work.rows.request.count label
    work.rows.state work.rows.after original.2.2.1
  rw [request.1] at rows
  have checked := (NativeGoldNttRelationData.check_spec tables shape proof original.2.2.2.2.1).1
  have payload : AvoidingExtension marker work.rows.after (NativeGoldNttRelationWire.folded work.rows.after proof) :=
    AvoidingExtension.absorb marker _ ⟨1, utf8 "packed NTT folded polynomials", _⟩
      (folded_frame shape proof checked width polynomial)
      (fun same => safe.2 _ (by simp) (congrArg (·.label) same))
  have trace := NativeGoldNttRelationSampling.compress_trace shape fuel (NativeGoldNttRelationWire.coefficientVariables shape)
    ⟨NativeGoldNttRelationWire.folded work.rows.after proof, []⟩ world
  have compressed := compression_using trace (AvoidingExtension marker)
    (fun _ => ⟨[], by simp, by simp [TranscriptFrame.encodeMany], rfl, by simp⟩)
    AvoidingExtension.trans (fun parent state next finished =>
      collect parent (utf8 "packed NTT coefficient compression") shape.width (by decide +kernel) state next finished)
    work.compression original.2.2.2.2.2.1
  exact bound.trans (rows.trans (payload.trans compressed))

end
end FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension
