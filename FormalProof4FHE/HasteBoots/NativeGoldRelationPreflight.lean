module
public import FormalProof4FHE.HasteBoots.NativeGoldSingleZeroReturned
public import FormalProof4FHE.HasteBoots.NativeRegistryAncestry
@[expose] public section

/-! Actual single `packed_relation::verify_canonical` preparation for
Brakedown. Proof factor/opening dimensions precede source contexts. The
canonical frame is (shape, contexts, roots); no deferred registry or batch
shape frame occurs on this protocol-12 path. Normalization is identity. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldRelationPreflight
open NativeGoldPackedShape (Shape)
open NativeGoldPackedZeroWire (First)
open NativePrefixCodec (Vector)
open NativeSharedLookupParent (Oracle)
open NativeBrakedownContext (RowDescription)
open NativeCanonicalLookupWire (Source)
open NativeRootMessage (Digest)
open NativeTranscript (Transcript)
open InputIndexedOracle (Input World)
open OracleProgram (Program bind run)

def initialCheck {C : Type} (shape : Shape) (sources : Vector (Oracle C)) (values : First) (openings : ℕ) : Bool :=
  !sources.val.isEmpty && NativeGoldPackedShape.admissible shape &&
    decide (sources.val.length = shape.numFactors.val) && decide (values.val.length = shape.numFactors.val) &&
    decide (openings = shape.numFactors.val) && values.val.all (fun row => decide (row.val.length = shape.width.val))

def sourceCheck {C : Type} (shape : Shape) (sources : Vector (Oracle C)) : Bool :=
  NativeGoldPackedShape.admissible shape && decide (sources.val.length = shape.numFactors.val) && !sources.val.isEmpty &&
    sources.val.all (fun source => decide (source.parameters.numVariables = shape.numVariables) && decide (source.parameters.width = shape.width))

def contexts (keys : Vector Source) : Vector Digest :=
  ⟨keys.val.map Prod.fst,by simpa only [List.length_map] using keys.property⟩
def roots (keys : Vector Source) : Vector Digest :=
  ⟨keys.val.map Prod.snd,by simpa only [List.length_map] using keys.property⟩

def digestVector : NativePrefixCodec.Codec (Vector Digest) := NativePrefixCodec.vector NativeByteCodec.digest
def payload (shape : Shape) (keys : Vector Source) : Input :=
  NativeGoldPackedShape.shapeCodec.encode shape ++ (digestVector.encode (contexts keys) ++ digestVector.encode (roots keys))
def bindSources (parent : Transcript) (shape : Shape) (keys : Vector Source) : Transcript :=
  NativeTranscript.appendBytes parent (NativeTranscript.utf8 "HasteBoots canonical packed relation v2") (payload shape keys)

structure Prepared where
  parent : Transcript
  keys : Vector Source

def begin {C : Type} (row : RowDescription C) (parent : Transcript) (shape : Shape) (sources : Vector (Oracle C))
    (values : First) (openings : ℕ) : Program (Transcript × Option Prepared) :=
  if initialCheck shape sources values openings then
    if sourceCheck shape sources then
      bind (NativeSharedLookupParent.contexts row sources.val) (fun computed => match computed with
        | none => .pure (parent,none)
        | some keys => if fits : keys.length < 2^64 then
            let prepared : Prepared := ⟨bindSources parent shape ⟨keys,fits⟩,⟨keys,fits⟩⟩
            .pure (prepared.parent,some prepared)
          else .pure (parent,none))
    else .pure (parent,none)
  else .pure (parent,none)

theorem initialCheck_iff {C : Type} (shape : Shape) (sources : Vector (Oracle C)) (values : First) (openings : ℕ) :
    initialCheck shape sources values openings = true ↔
    sources.val ≠ [] ∧ NativeGoldPackedShape.Admitted shape ∧ sources.val.length = shape.numFactors.val ∧
      values.val.length = shape.numFactors.val ∧ openings = shape.numFactors.val ∧
      ∀ row ∈ values.val, row.val.length = shape.width.val := by
  simp only [initialCheck,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,
    NativeGoldPackedShape.admissible_iff,decide_eq_true_eq,List.all_eq_true,and_assoc]

theorem sourceCheck_iff {C : Type} (shape : Shape) (sources : Vector (Oracle C)) : sourceCheck shape sources = true ↔
    NativeGoldPackedShape.Admitted shape ∧ sources.val.length = shape.numFactors.val ∧ sources.val ≠ [] ∧
      ∀ source ∈ sources.val, source.parameters.numVariables = shape.numVariables ∧ source.parameters.width = shape.width := by
  simp only [sourceCheck,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,
    NativeGoldPackedShape.admissible_iff,decide_eq_true_eq,List.all_eq_true,and_assoc]

theorem begin_origin {C : Type} (row : RowDescription C) (parent : Transcript) (shape : Shape) (sources : Vector (Oracle C))
    (values : First) (openings : ℕ) (world : World) (after : Transcript) (prepared : Prepared)
    (executed : (run (begin row parent shape sources values openings) world).run.1 = (after,some prepared)) :
    initialCheck shape sources values openings = true ∧ sourceCheck shape sources = true ∧
      (run (NativeSharedLookupParent.contexts row sources.val) world).run.1 = some prepared.keys.val ∧
      prepared.parent = bindSources parent shape prepared.keys ∧ after = prepared.parent := by
  unfold begin at executed
  split at executed
  · rename_i initial
    split at executed
    · rename_i dimensions
      simp only [OracleProgram.run_bind,ObservationReplay.run_bind] at executed
      cases computed : (run (NativeSharedLookupParent.contexts row sources.val) world).run.1 with
      | none => simp only [computed,run,CanonicalTranscriptSampler.run_pure] at executed; cases executed
      | some keys =>
          simp only [computed] at executed
          split at executed
          · rename_i fits
            simp only [run,CanonicalTranscriptSampler.run_pure] at executed
            obtain ⟨parentAt,preparedAt⟩ := Prod.mk.inj executed
            cases Option.some.inj preparedAt
            exact ⟨initial,dimensions,rfl,rfl,parentAt.symm⟩
          · simp only [run,CanonicalTranscriptSampler.run_pure] at executed; cases executed
    · simp only [run,CanonicalTranscriptSampler.run_pure] at executed; cases executed
  · simp only [run,CanonicalTranscriptSampler.run_pure] at executed; cases executed

theorem bindSources_input (parent : Transcript) (shape : Shape) (keys : Vector Source) :
    (bindSources parent shape keys).input = parent.input ++ TranscriptFrame.encode
      ⟨1,NativeTranscript.utf8 "HasteBoots canonical packed relation v2",payload shape keys⟩ := rfl

end FormalProof4FHE.HasteBoots.NativeGoldRelationPreflight
