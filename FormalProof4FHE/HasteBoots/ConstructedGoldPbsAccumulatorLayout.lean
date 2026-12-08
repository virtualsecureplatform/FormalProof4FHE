module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindSplit
public import FormalProof4FHE.HasteBoots.DecodedAccumulatorTrace
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsAccumulatorLayout
open NativeFields (Goldilocks)
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsBlindSplit (shape publicInitial)
open ConstructedGoldPbsExperiment (claimedAccumulator)
open ConstructedGoldPbsBlindSplit (poly Tables WrongDuplicate)
noncomputable section

/-- Read a four-lane physical table in the verifier's accumulator coordinates. -/
def matrix (flat : ℕ → Fin 4 → Goldilocks) : AccumulatorMatrixSoundness.Table Goldilocks 4 8 10 :=
  fun cell => flat (FlatMatrixFold.index ((1+10)+8) cell).val

theorem decode_matrix (flat : ℕ → Fin 4 → Goldilocks) (row : Fin 1024) (half : Bool) :
    DecodedAccumulatorRows.decode (cells := 8) (lanes := 2) (rows := 10) (matrix flat) row half =
      poly flat row.val half := by
  funext index
  obtain ⟨⟨cell,lane⟩,rfl⟩ := (PackedAccumulatorTrace.polynomial 8 2).surjective index
  simp only [DecodedAccumulatorRows.decode, Equiv.symm_apply_apply, matrix,
    AccumulatorPackedQueries.coordinate_index, poly, NativeGoldNttLinkEvents.block,
    PackedAccumulatorTrace.polynomial_val]
  simp only [show 0 < 4 by decide, dite_true, Equiv.apply_symm_apply]
  apply congrArg₂ flat
  · have h := lane.isLt
    change lane.val < 4 at h
    omega
  · apply Fin.ext
    dsimp only
    have := lane.isLt
    change lane.val < 4 at this
    omega

/-- Violating duplication on any active polynomial row violates the packed
accumulator constraints on the same physical difference and radix tables. -/
theorem duplicate_failure (source : Tables)
    (packed : AccumulatorMatrixSoundness.Sources Goldilocks 4 8 10)
    (diff : packed.difference = matrix source.difference)
    (copies : ∀ half, DecodedAccumulatorConstraints.duplicate (lanes := 2) packed half =
      matrix (source.radix half)) (wrong : WrongDuplicate source) :
    ¬ AccumulatorMatrixSoundness.Holds packed := by
  rintro holds
  obtain ⟨round,half,copy,unequal⟩ := wrong
  let row : Fin 1024 := ⟨round.val, lt_trans round.isLt (by decide)⟩
  have equal := DecodedAccumulatorConstraints.duplicate_rows_of_holds (lanes := 2) packed holds row half copy
  rw [copies, diff, decode_matrix, decode_matrix] at equal
  exact unequal equal

/-- Keep the public endpoints and row indices, reading every committed
accumulator source from the candidate tables of the forging run. -/
def sources (source : Tables) {Memory : Type} (ctx : Context Memory) :
    AccumulatorMatrixSoundness.Sources Goldilocks 4 8 10 :=
  { initial := PackedAccumulatorTrace.endpoint (c := 8) (lanes := 2) (RingHom.id Goldilocks) (publicInitial ctx)
    final := PackedAccumulatorTrace.endpoint (c := 8) (lanes := 2) (RingHom.id Goldilocks) (claimedAccumulator ctx)
    start := (FlatMatrixFold.index 10).symm (AccumulatorTrace.wrap shape)
    finish := (FlatMatrixFold.index 10).symm (AccumulatorTrace.last shape)
    input := matrix source.input
    product := matrix source.product
    difference := matrix source.difference
    external := matrix source.external
    output := matrix source.output
    duplicateA := matrix (source.radix false)
    duplicateB := matrix (source.radix true) }

theorem trace_sources (source : Tables) {Memory : Type} (ctx : Context Memory) :
    DecodedAccumulatorRows.tables (lanes := 2) (sources source ctx) =
      ConstructedGoldPbsBlindSplit.trace source := by
  have rows (flat : ℕ → Fin 4 → Goldilocks) :
      DecodedAccumulatorRows.decode (cells := 8) (lanes := 2) (rows := 10) (matrix flat) =
        fun row => poly flat row.val := funext fun row => funext fun half => decode_matrix flat row half
  simp only [DecodedAccumulatorRows.tables, sources, ConstructedGoldPbsBlindSplit.trace, rows]
  rfl

theorem constraints_failure (source : Tables) {Memory : Type} (ctx : Context Memory)
    (wrong : ConstructedGoldPbsBlindSplit.WrongArithmetic source ∨ WrongDuplicate source) :
    ¬ AccumulatorMatrixSoundness.Holds (sources source ctx) := by
  rintro holds
  rcases wrong with arithmetic | duplicate
  · exact arithmetic (trace_sources source ctx ▸
      DecodedAccumulatorConstraints.arithmetic_of_holds (lanes := 2) _ holds)
  · exact duplicate_failure source _ rfl (fun half => by cases half <;> rfl) duplicate holds

theorem linkage_failure (source : Tables) {Memory : Type} (ctx : Context Memory)
    (wrong : ConstructedGoldPbsBlindSplit.WrongLinkage source ctx) :
    ¬ AccumulatorEndpointSoundness.FullHolds (sources source ctx) := by
  intro holds
  let rounds : PackedAccumulatorTrace.Rounds 10 := ⟨728, by decide, by decide⟩
  have link := DecodedAccumulatorTrace.linkage_of_holds (lanes := 2) (sources source ctx)
    rounds rfl rfl holds
  rw [trace_sources] at link
  apply wrong
  simpa only [sources, DecodedAccumulatorTrace.endpoint_unpack, rounds, PackedAccumulatorTrace.Rounds.shape, shape, Nat.reducePow, Nat.reduceAdd] using link

open ProbabilityTheory
/-- One fresh packed query tests all three constraints on the fixed tables. -/
theorem fresh_failure_bound [SampleableType (Fin 4 → Goldilocks)]
    (nodes : PackedSumcheckRound.Node 4 ↪ Goldilocks) (source : Tables) {Memory : Type} (ctx : Context Memory)
    (wrong : ConstructedGoldPbsBlindSplit.WrongArithmetic source ∨
      ConstructedGoldPbsBlindSplit.WrongLinkage source ctx ∨ WrongDuplicate source) :
    Pr{let query ← MatrixCompression.sample nodes 19}[
      AccumulatorEndpointSoundness.FullCheck (sources source ctx) query] ≤
        19 * ((7 : ENNReal) / Fintype.card Goldilocks)^4 := by
  apply AccumulatorEndpointSoundness.fresh_full_bound
  intro holds
  rcases wrong with arithmetic | linkage | duplicate
  · exact constraints_failure source ctx (Or.inl arithmetic) holds.1
  · exact linkage_failure source ctx linkage holds
  · exact constraints_failure source ctx (Or.inr duplicate) holds.1

theorem fresh_rate_le : 19 * ((7 : ENNReal) / Fintype.card Goldilocks)^4 ≤ 1 / 2^240 := by
  rw [NativeFields.goldilocks_card]
  norm_num only [NativeFields.goldilocksModulus, Nat.cast_ofNat]
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow]

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsAccumulatorLayout
