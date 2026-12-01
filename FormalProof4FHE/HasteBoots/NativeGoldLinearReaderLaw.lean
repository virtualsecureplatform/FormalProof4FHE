module
public import FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts
@[expose] public section

/-! Conditional coefficient laws for a literal native linear reader at its
actual first positive containing-program read. The canonical monitor uses
the observed hash cache and freshness follows from the first-read history.
Events and the original phase are held fixed on that posterior fiber.
This does not identify adaptive source/parameter families across worlds or
replace the full native compression query by an independent query. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldLinearReaderLaw
open NativeGoldLinearReaders (Reader)
open NativeGoldLinearReaderCuts (phase)
open NativeGoldNttRelationSampling (Compression)
open NativeTranscript (Transcript Observation)
open NativeUsizeMessage (Usize)
open NativeRootMessage (Digest)
open NativeFields (Goldilocks goldilocksModulus)
open InputIndexedOracle (Input World law)
open OracleProgram (Program run runPrefix)
open OracleComp OracleSpec MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section
variable {width : Usize} {fuel : ℕ} {world : World} {base : Transcript}
  {after : Compression} {log : List Observation} {ordinal : ℕ}

/-- The auxiliary hash monitor is derived from the exact preceding history. -/
def samplerState (history : List Observation) :
    CheckpointExecution.State (Input := Input) (Digest := Digest) NativeMerkleShapeFamily.shape :=
  { CheckpointExecution.empty NativeMerkleShapeFamily.shape with hash := JointHashCache.project history }

theorem values (reader : Reader width fuel world base after log ordinal) :
    NativeFieldVectorLaw.values goldilocksModulus fuel width.val (phase reader) world =
      some (fun index : Fin width.val => (reader.entry.1.state.values[index.val]?.getD 0 : Goldilocks)) := by
  have actual := NativeFieldVectorLaw.finished_values goldilocksModulus fuel reader.entry.1.request.count.val
    (NativePrimeRequest.prepare reader.entry.1.request.before .vector) reader.entry.1.request.label world
    reader.entry.1.state reader.entry.1.after reader.checked.1
  have count : reader.entry.1.request.count = width := congrArg NativeGoldNttRelationSampling.Request.count reader.requested
  change NativeFieldVectorLaw.values goldilocksModulus fuel reader.entry.1.request.count.val (phase reader) world = _ at actual
  have transfer (n m : ℕ) (same : n = m) :
      (NativeFieldVectorLaw.values goldilocksModulus fuel n (phase reader) world =
        some (fun index : Fin n => (reader.entry.1.state.values[index.val]?.getD 0 : Goldilocks))) →
      (NativeFieldVectorLaw.values goldilocksModulus fuel m (phase reader) world =
        some (fun index : Fin m => (reader.entry.1.state.values[index.val]?.getD 0 : Goldilocks))) := by
    cases same
    exact id
  exact transfer _ _ (congrArg Fin.val count) actual

theorem conditional_uniform {A : Type} (program : Program A)
    (reader : Reader width fuel world base after log ordinal)
    (first : ProgramFirstStreamRead.First program world (phase reader).pending.input)
    (budget : ℕ) (event : (Fin width.val → Goldilocks) → Prop) :
    (law[|{other | (runPrefix first.position program other).run = (runPrefix first.position program world).run}])
      {other | (NativeFieldVectorLaw.values goldilocksModulus budget width.val (phase reader) other).elim False event} =
      BudgetedUniformSequence.completion (CanonicalCoefficientVector.scalar goldilocksModulus 1) budget width.val *
        Pr{let value ← $ᵗ (Fin width.val → Goldilocks)}[event value] := by
  exact NativeFieldVectorLaw.conditional_uniform (OracleProgram.prefix_replay first.position program) world
    NativeGoldColumnAuthentication.encoding (fun _ => 0) NativeMerkleShapeFamily.shape
    (samplerState (runPrefix first.position program world).run.2) rfl goldilocksModulus (by decide +kernel) budget width.val
    (phase reader) (CausalStreamExposure.firstRead_fresh OracleProgramMachine.step
      (runPrefix first.position program world).run _ first.selected world _) event

theorem eventual_le_uniform {A : Type} (program : Program A)
    (reader : Reader width fuel world base after log ordinal)
    (first : ProgramFirstStreamRead.First program world (phase reader).pending.input)
    (event : (Fin width.val → Goldilocks) → Prop) :
    (law[|{other | (runPrefix first.position program other).run = (runPrefix first.position program world).run}])
      {other | ∃ budget, (NativeFieldVectorLaw.values goldilocksModulus budget width.val (phase reader) other).elim False event} ≤
        Pr{let value ← $ᵗ (Fin width.val → Goldilocks)}[event value] := by
  exact NativeFieldVectorLaw.eventual_le_uniform (OracleProgram.prefix_replay first.position program) world
    NativeGoldColumnAuthentication.encoding (fun _ => 0) NativeMerkleShapeFamily.shape
    (samplerState (runPrefix first.position program world).run.2) rfl goldilocksModulus (by decide +kernel) width.val
    (phase reader) (CausalStreamExposure.firstRead_fresh OracleProgramMachine.step
      (runPrefix first.position program world).run _ first.selected world _) event

end
end FormalProof4FHE.HasteBoots.NativeGoldLinearReaderLaw
