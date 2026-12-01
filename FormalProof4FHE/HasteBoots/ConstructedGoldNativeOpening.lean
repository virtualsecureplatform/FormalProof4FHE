module
public import FormalProof4FHE.HasteBoots.ConstructedGoldArithmeticCalibration
public import FormalProof4FHE.HasteBoots.GoldHistoryPublicExtraction
public import FormalProof4FHE.HasteBoots.NativeGoldBatchRectangularAcceptance
public import FormalProof4FHE.HasteBoots.NativeGoldConstructedSource
@[expose] public section

/-! Native opening contexts borrow the same immutable role objects as the
whole-PBS arithmetic bound. All runtime data, including raw Goldilocks words,
remain unchanged. Constructor receipts discharge code provenance, geometry,
decoder radius and the exact native opening rate; none are verifier inputs. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening
open ClassicalGoldRoleBundle (Bundle Stage roleIndex entry parameters)
open ConstructedGoldArithmeticCalibration (role radius)
open NativeGoldBatchPcsProgram (Context)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
noncomputable section
local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

/-- Borrow a retained parameter object without replacing any runtime data. -/
def context (bundle : Bundle) (stage : Stage) (runtime : Context) : Context :=
  { runtime with parameters := parameters bundle stage }

theorem runtime_preserved (bundle : Bundle) (stage : Stage) (runtime : Context) :
    (context bundle stage runtime).tables = runtime.tables ∧
    (context bundle stage runtime).parent = runtime.parent ∧
    (context bundle stage runtime).root = runtime.root ∧
    (context bundle stage runtime).queries = runtime.queries ∧
    (context bundle stage runtime).values = runtime.values ∧
    (context bundle stage runtime).opening = runtime.opening ∧
    (context bundle stage runtime).fieldFuel = runtime.fieldFuel :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The allocation receipt supplies provenance for this actual call context. -/
def origin (bundle : Bundle) (stage : Stage) (runtime : Context) :
    CacheBackedCodeOrigin.Origin (context bundle stage runtime) :=
  NativeGoldConstructedSource.origin (NativeGoldRoleConstruction.ofCalibrated bundle) stage runtime

/-- Calibration retains the runtime tables and opening, rather than an empty
parameter-only representative used for event indexing. -/
def target (bundle : Bundle) (stage : Stage) (runtime : Context) :
    PrivateCoinExecutableSoundness.Target :=
  ConstructedGoldTargets.target (entry bundle (roleIndex stage))
    (ClassicalGoldRoleBundle.entry_good bundle (roleIndex stage)) (role stage)
    (ConstructedGoldRoleSourceDescriptors.entry_admitted bundle (roleIndex stage))
    (context bundle stage runtime) rfl

theorem geometry (bundle : Bundle) (stage : Stage) (runtime : Context) :
    GoldHistorySourceTable.Geometry (context bundle stage runtime).parameters :=
  NativeGoldConstructedSource.geometry (NativeGoldRoleConstruction.ofCalibrated bundle) stage runtime

theorem radius_small (bundle : Bundle) (stage : Stage) (runtime : Context) :
    3*radius stage < (context bundle stage runtime).parameters.code.blocks.val -
      (context bundle stage runtime).parameters.code.messageBlocks.val+1 := by
  let calibrated := target bundle stage runtime
  have valid : radius stage < Fintype.card NativeFields.Goldilocks ∧
      3*radius stage < Code.minDist (BlockCode.code
        (NativeGoldBatchResponseMeaning.Domain (context bundle stage runtime)
          ((origin bundle stage runtime).primitiveAt _ rfl))
        (context bundle stage runtime).parameters.code.messageBlocks.val
        (context bundle stage runtime).parameters.code.blockWidth.val :
          Set (NativeGoldBatchConcreteColumnFamily.Position (context bundle stage runtime) →
            NativeGoldBatchConcreteColumnFamily.Symbol (context bundle stage runtime))) :=
    NativeGoldBatchCalibration.radius_valid calibrated.ctx calibrated.tables
    calibrated.message calibrated.block calibrated.blowup calibrated.constructed
    calibrated.primitive calibrated.role calibrated.compatible
  rw [(origin bundle stage runtime).distanceAt (context bundle stage runtime) rfl] at valid
  exact valid.2

/-- Raw-native field proximity and ordered columns have exactly the rate in
the allocated whole-PBS ledger, including the actual stored query quota. -/
theorem loss_eq_opening (bundle : Bundle) (stage : Stage) (runtime : Context) :
    NativeGoldBatchFieldProximity.loss (context bundle stage runtime)
        ((origin bundle stage runtime).primitiveAt _ rfl) +
      NativeGoldBatchProfileColumnExposure.loss (context bundle stage runtime)
        ((origin bundle stage runtime).primitiveAt _ rfl) (radius stage) =
      (GoldPBSArithmeticCalibration.opening (role stage)
        (parameters bundle stage).queries.val : ENNReal) := by
  have compatible : NativeGoldBatchCalibration.Matches (context bundle stage runtime) (role stage) :=
    (target bundle stage runtime).compatible
  rw [NativeGoldBatchArithmetic.combined _ (origin bundle stage runtime).tables
    (origin bundle stage runtime).request.message (origin bundle stage runtime).request.block
    (origin bundle stage runtime).request.blowup ((origin bundle stage runtime).constructedAt _ rfl),
    compatible.width,compatible.height,compatible.message,
    GoldPBSArithmeticCalibration.opening_coe]
  rfl

theorem loss_le (bundle : Bundle) (stage : Stage) (runtime : Context) :
    NativeGoldBatchFieldProximity.loss (context bundle stage runtime)
        ((origin bundle stage runtime).primitiveAt _ rfl) +
      NativeGoldBatchProfileColumnExposure.loss (context bundle stage runtime)
        ((origin bundle stage runtime).primitiveAt _ rfl) (radius stage) ≤
      ((1/2^164 + 1/2^141 : NNReal) : ENNReal) := by
  rw [loss_eq_opening]
  exact_mod_cast GoldPBSArithmeticCalibration.opening_le (role stage)
    (parameters bundle stage).queries.val (ClassicalGoldRoleBundle.stage_geometry bundle stage).2.2.2

/-- Actual native acceptance supplies the raw rectangular view, with no
caller-supplied code, primitive-root or geometry certificate. -/
theorem accepted_view {Memory : Type} (bundle : Bundle) (stage : Stage) (runtime : Context)
    (dummy : Digest) (world : InputIndexedOracle.World) (work : NativeGoldBatchPcsProgram.Prepared)
    (history : List Observation) (choose : NativeGoldBatchPcsProgram.Scheduler Memory)
    (fuel : ℕ) (memory : Memory)
    (accepted : NativeGoldBatchAnySourceRisk.Accepted world history
      (context bundle stage runtime) choose fuel memory work)
    (truthful : ObservationReplay.Agrees world history)
    (noDisagreement : ¬CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding
      dummy NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy history)) :
    Nonempty (NativeGoldBatchRectangularAcceptance.View dummy (context bundle stage runtime)
      world work history ((origin bundle stage runtime).primitiveAt _ rfl)) :=
  NativeGoldBatchRectangularAcceptance.accepted_view dummy _ world work
    (origin bundle stage runtime).tables (origin bundle stage runtime).request.message
    (origin bundle stage runtime).request.block (origin bundle stage runtime).request.blowup
    ((origin bundle stage runtime).constructedAt _ rfl) _ history choose fuel memory accepted truthful noDisagreement

/-- The public extractor reads the immutable complete-history owner. Raw
representatives are authenticated before their field interpretations decode. -/
def publicCube (bundle : Bundle) (stage : Stage) (runtime : Context)
    (dummy contextDigest root : Digest) (history : List Observation) :=
  GoldHistoryPublicExtraction.cube (context bundle stage runtime) dummy contextDigest root history
    (radius stage) ((origin bundle stage runtime).capacityAt _ rfl) (geometry bundle stage runtime)

theorem publicCube_eq_analysis (bundle : Bundle) (stage : Stage) (runtime : Context)
    (dummy contextDigest root : Digest) (history : List Observation) :
    publicCube bundle stage runtime dummy contextDigest root history =
      GoldHistorySourceTable.table (parameters bundle stage)
        ((origin bundle stage runtime).primitiveAt _ rfl) ((origin bundle stage runtime).capacityAt _ rfl)
        dummy contextDigest root history (radius stage) (geometry bundle stage runtime) :=
  GoldHistoryPublicExtraction.cube_eq_analysis _ (origin bundle stage runtime) dummy contextDigest root history
    (radius stage) (radius_small bundle stage runtime) (geometry bundle stage runtime)

/-- Preparation, native parsing and first-field recovery identify the whole
source cube with the public extractor, without an incoming source equality. -/
theorem batch_source_eq_public (bundle : Bundle) (stage : Stage) (runtime : Context)
    (dummy : Digest) (world : InputIndexedOracle.World) (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram
      (context bundle stage runtime)) world).run.1 = .prepared work)
    (framed : NativeGoldBatchSourceRisk.Framed (context bundle stage runtime))
    (responseFits : (NativeGoldBatchResponseBinding.payload runtime.opening).length < TranscriptFrame.lengthLimit)
    (decoded : NativeGoldBatchChallengeLink.View)
    (parsed : NativeGoldBatchChallengeLink.parse (NativeGoldBatchColumnRequestLaw.input
      (context bundle stage runtime) work world) = some decoded)
    (history : List Observation) (sourceLog : NativeRootFamilySourceSelection.Log)
    (recovered : NativeGoldBatchFirstFieldSource.recover dummy history decoded.field = some sourceLog) :
    BatchOpeningNativeObligation.source dummy (context bundle stage runtime)
        ((origin bundle stage runtime).primitiveAt _ rfl) ((origin bundle stage runtime).capacityAt _ rfl)
        world work prepared decoded (radius stage) sourceLog =
      publicCube bundle stage runtime dummy
        (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle stage))) runtime.root history :=
  GoldHistoryPublicExtraction.batch_source_eq_public dummy _ (origin bundle stage runtime)
    world work prepared framed responseFits decoded parsed history sourceLog recovered
    (radius stage) (radius_small bundle stage runtime)

/-- Falsity is stated directly against the executable public-history cube,
at an original batch index even when several queries share a response group. -/
def PublicWrong (bundle : Bundle) (stage : Stage) (runtime : Context)
    (dummy : Digest) (world : InputIndexedOracle.World) (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram
      (context bundle stage runtime)) world).run.1 = .prepared work)
    (history : List Observation) : Prop :=
  ∃ index : NativeGoldBatchRectangularData.Query work,
    (fun lane : Fin (parameters bundle stage).width.val =>
      NativeGoldBatchFixedResponseData.claimed work.binding.values index.val lane.val) ≠
      (BatchOpeningNativeObligation.query (context bundle stage runtime) world work prepared index).query.fold
        (publicCube bundle stage runtime dummy
          (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle stage))) runtime.root history)

/-- An actually wrong public-cube opening supplies the existing causal
ideal-oracle falsity event. Snapshot and decoder identities are derived. -/
theorem public_wrong_implies_falseClaim (bundle : Bundle) (stage : Stage) (runtime : Context)
    (dummy : Digest) (world : InputIndexedOracle.World) (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram
      (context bundle stage runtime)) world).run.1 = .prepared work)
    (framed : NativeGoldBatchSourceRisk.Framed (context bundle stage runtime))
    (responseFits : (NativeGoldBatchResponseBinding.payload runtime.opening).length < TranscriptFrame.lengthLimit)
    (decoded : NativeGoldBatchChallengeLink.View)
    (parsed : NativeGoldBatchChallengeLink.parse (NativeGoldBatchColumnRequestLaw.input
      (context bundle stage runtime) work world) = some decoded)
    (history : List Observation)
    (wrong : PublicWrong bundle stage runtime dummy world work prepared history) :
    NativeGoldBatchCausalCoverage.FalseClaim dummy (context bundle stage runtime)
      ((origin bundle stage runtime).primitiveAt _ rfl) work decoded history
      ((origin bundle stage runtime).capacityAt _ rfl) (radius stage) := by
  apply (BatchOpeningNativeObligation.false_claim_iff dummy (context bundle stage runtime)
    ((origin bundle stage runtime).primitiveAt _ rfl) ((origin bundle stage runtime).capacityAt _ rfl)
    world work prepared decoded history (radius stage) framed responseFits parsed).mpr
  intro sourceLog recovered
  obtain ⟨index,different⟩ := wrong
  refine ⟨index,?_⟩
  rw [batch_source_eq_public bundle stage runtime dummy world work prepared framed responseFits
    decoded parsed history sourceLog recovered]
  exact different

end
end FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening
