module
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource
public import FormalProof4FHE.HasteBoots.ScalarPublicSourceModel
public import FormalProof4FHE.HasteBoots.SourceFrontierStability
public import FormalProof4FHE.HasteBoots.NativeGoldScalarQueryMeaning
public import FormalProof4FHE.HasteBoots.ScalarNativeSourceHealing
@[expose] public section

/-! Original allocated four-lane Gold sources supply the actual degree-three
extension scalar factors. Low lane bits precede row bits; raw authentication,
the immutable source log and every unused lane remain part of the source. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource
open ClassicalGoldRoleBundle (Bundle Stage roleIndex parameters)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open NativeFields (Goldilocks)
open NativeExtensionFields (Goldilocks3 goldilocksBasis)
open NativeGoldExtensionArithmetic (Word)
open MatrixFold (Cube)
noncomputable section

abbrev Original (stage : Stage) := roleIndex stage = 0 ∨ roleIndex stage = 2

def packed (bundle : Bundle) (stage : Stage) (original : Original stage)
    (dummy contextDigest root : Digest) (history : List Observation) :
    Cube (parameters bundle stage).numVariables.val → Fin 4 → Goldilocks :=
  fun cell lane => ConstructedGoldNativeSource.logical bundle stage dummy contextDigest root history
    (parameters bundle stage).numVariables.val cell
    (Fin.cast (ConstructedGoldRoleSourceDescriptors.source_width bundle stage original).symm lane)

/-- This full scalar source retains the fourth original coefficient lane.
No zero-padding premise or source table selected by the query is introduced. -/
def scalar (bundle : Bundle) (stage : Stage) (original : Original stage)
    (dummy contextDigest root : Digest) (history : List Observation) :
    Cube (2+(parameters bundle stage).numVariables.val) → Goldilocks3 :=
  ScalarPublicSourceModel.packed (d := 3) (padding := 1) rfl
    (packed bundle stage original dummy contextDigest root history)

theorem packed_eq_public (bundle : Bundle) (stage : Stage) (original : Original stage)
    (runtime : NativeGoldBatchPcsProgram.Context) (dummy contextDigest root : Digest) (history : List Observation) :
    packed bundle stage original dummy contextDigest root history =
      ScalarPublicSourceModel.publicPacked (padding := 1) (ConstructedGoldNativeOpening.context bundle stage runtime)
        dummy contextDigest root history (ConstructedGoldArithmeticCalibration.radius stage)
        ((ConstructedGoldNativeOpening.origin bundle stage runtime).capacityAt _ rfl)
        (ConstructedGoldNativeOpening.geometry bundle stage runtime)
        (ConstructedGoldRoleSourceDescriptors.source_width bundle stage original) := by
  exact (congrArg (fun table => fun cell lane => table cell
    (Fin.cast (ConstructedGoldRoleSourceDescriptors.source_width bundle stage original).symm lane))
    (ConstructedGoldNativeSource.publicCube_eq_logical bundle stage runtime dummy contextDigest root history)).symm

theorem scalar_eq_public (bundle : Bundle) (stage : Stage) (original : Original stage)
    (runtime : NativeGoldBatchPcsProgram.Context) (dummy contextDigest root : Digest) (history : List Observation) :
    scalar bundle stage original dummy contextDigest root history =
      ScalarPublicSourceModel.publicScalar (padding := 1) (c := 2) (ConstructedGoldNativeOpening.context bundle stage runtime)
        dummy contextDigest root history (ConstructedGoldArithmeticCalibration.radius stage)
        ((ConstructedGoldNativeOpening.origin bundle stage runtime).capacityAt _ rfl)
        (ConstructedGoldNativeOpening.geometry bundle stage runtime)
        (ConstructedGoldRoleSourceDescriptors.source_width bundle stage original) rfl := by
  unfold scalar ScalarPublicSourceModel.publicScalar
  rw [packed_eq_public bundle stage original runtime]
  rfl

theorem scalar_evaluate (bundle : Bundle) (stage : Stage) (original : Original stage)
    (dummy contextDigest root : Digest) (history : List Observation)
    (point : Fin (2+(parameters bundle stage).numVariables.val) → Goldilocks3) :
    ExtensionQuery.evaluate _ point (scalar bundle stage original dummy contextDigest root history) =
      ExtensionLookupTerminal.sourceTruth (d := 3) (padding := 1) rfl point
        (packed bundle stage original dummy contextDigest root history) :=
  (LookupSourceFlattening.sourceTruth_eq_evaluate rfl point _).symm

theorem scalar_query (bundle : Bundle) (stage : Stage) (original : Original stage)
    (dummy contextDigest root : Digest) (history : List Observation)
    (point : Fin (2+(parameters bundle stage).numVariables.val) → Goldilocks3) :
    (ExtensionLookupTerminal.sourceQuery goldilocksBasis (d := 3) (padding := 1) rfl point).evaluate
        (packed bundle stage original dummy contextDigest root history) =
      PaddedExtension.encode (padding := 1) goldilocksBasis
        (ExtensionQuery.evaluate _ point (scalar bundle stage original dummy contextDigest root history)) :=
  LookupSourceFlattening.source_query_evaluate goldilocksBasis rfl point _

/-- The actual checked raw point supplies all lane and row coordinates. -/
def point (n : ℕ) (raw : List Word) (checked : NativeScalarQueryShape.check n 4 raw.length = true) :
    Fin (2+n) → Goldilocks3 :=
  NativeGoldScalarQueryMeaning.fullPoint (padding := 1) n raw checked

/-- The native returned list and full scalar point retain every original
coordinate, rather than replacing it with independently sampled values. -/
theorem point_values (n : ℕ) (raw : List Word) (checked : NativeScalarQueryShape.check n 4 raw.length = true) :
    raw.map NativeFieldWire.goldExtensionValue = List.ofFn (point n raw checked) := by
  have length : raw.length = 2+n := (NativeScalarQueryShape.checked_length n 4 raw.length checked).symm
  apply List.ext_getElem
  · simp only [List.length_map,List.length_ofFn,length]
  · intro index inside other
    simp only [List.getElem_map,point]
    erw [List.getElem_ofFn]
    rfl

/-- The honest terminal of the actual native scalar chain is the expression
of MLEs of these same original raw public-history sources. -/
theorem native_terminal {Factor Term : Type} [Fintype Term]
    (bundle : Bundle) (stage : Stage) (original : Original stage) (dummy : Digest)
    (contexts roots : Factor → Digest) (history : List Observation)
    (arity : Term → ℕ) (coefficient : Term → Goldilocks3)
    (indices : (term : Term) → Fin (arity term) → Factor) (raw : List Word)
    (checked : NativeScalarQueryShape.check (parameters bundle stage).numVariables.val 4 raw.length = true) :
    ScalarNativeSourceHealing.truth arity coefficient indices (2+(parameters bundle stage).numVariables.val)
        (fun factor => scalar bundle stage original dummy (contexts factor) (roots factor) history) raw =
      PackedSumcheckRound.expression arity coefficient indices (fun factor =>
        ExtensionQuery.evaluate _ (point _ raw checked)
          (scalar bundle stage original dummy (contexts factor) (roots factor) history)) := by
  unfold ScalarNativeSourceHealing.truth
  rw [point_values _ raw checked]
  exact ScalarSourcePolynomial.terminal arity coefficient indices _ _ _

theorem native_query (bundle : Bundle) (stage : Stage) (original : Original stage)
    (dummy contextDigest root : Digest) (history : List Observation) (raw : List Word)
    (checked : NativeScalarQueryShape.check (parameters bundle stage).numVariables.val 4 raw.length = true) :
    ((NativeGoldScalarQuery.scalarQuery (parameters bundle stage).numVariables.val 4 raw).bind
      (NativeGoldCoefficientsQuery.interpret 4 (parameters bundle stage).numVariables.val)).map
        (fun query => query.evaluate (packed bundle stage original dummy contextDigest root history)) =
      some (PaddedExtension.encode (padding := 1) goldilocksBasis
        (ExtensionQuery.evaluate _ (point _ raw checked)
          (scalar bundle stage original dummy contextDigest root history))) := by
  rw [NativeGoldScalarQueryMeaning.scalarQuery_evaluate (padding := 1) _ raw checked,scalar_evaluate]
  rfl

/-- Positive reads freeze the earlier source even when its first snapshot is
created by this read. No new oracle answer chooses the honest scalar table. -/
theorem scalar_read (bundle : Bundle) (stage : Stage) (original : Original stage)
    (dummy contextDigest root : Digest) (before after : List Observation)
    (input : InputIndexedOracle.Input) (offset : ℕ) (values : InputIndexedOracle.Input) (positive : values ≠ [])
    (resolved : (contextDigest,root) ∈ NativeParentLedger.resolve
      (NativeRootFamilyHistory.reconstruct NativeGoldColumnAuthentication.encoding dummy before).1.1
      (NativeRootFamilyHistory.reconstruct NativeGoldColumnAuthentication.encoding dummy before).1.2 input) :
    scalar bundle stage original dummy contextDigest root (before ++ .output input offset values :: after) =
      scalar bundle stage original dummy contextDigest root before := by
  unfold scalar packed ConstructedGoldNativeSource.logical
  rw [SourceFrontierStability.selected_read dummy before after contextDigest root input offset values positive resolved]

theorem row_positive (bundle : Bundle) (stage : Stage) (original : Original stage) :
    0 < (parameters bundle stage).numVariables.val := by
  have size := (ClassicalGoldRoleBundle.stage_geometry bundle stage).1
  rcases original with first | final
  · rw [size,first]
    decide +kernel
  · rw [size,final]
    decide +kernel

end
end FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource
