module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroCost
public import FormalProof4FHE.HasteBoots.NativeGoldMonomialWire
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttParent
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroGrowth
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMonomialZeroCost
open NativeGoldPackedShape (Shape shapeCodec)
open NativeGoldSingleZeroVerifier (steps initial run_steps)
open ConstructedGoldPbsExternalZeroGrowth
open ConstructedGoldPbsExternalRetryRisk (Slow)
open ConstructedGoldPbsExternalVerifier (observationWork)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

/-- The monomial identity uses three factors and the two terms X₀X₁ − X₂. -/
def calibratedProductShape : Shape := ⟨19,4,3,
  ⟨[(1,⟨[0,1],by decide⟩),(NativeGoldArithmetic.neg 1,⟨[2],by decide⟩)],by decide⟩⟩

theorem product_shape (pp : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (vars : pp.numVariables.val = 19) (width : pp.width.val = 4) : NativeGoldMonomialWire.productShape pp = calibratedProductShape := by
  unfold NativeGoldMonomialWire.productShape calibratedProductShape
  rw [show pp.numVariables = 19 from Fin.ext vars,show pp.width = 4 from Fin.ext width]

private theorem product_prices (proof : NativeGoldPackedZeroWire.Instance) (u : ℕ) (room : 296 ≤ u)
    (first : (NativeGoldPackedZeroWire.firstCodec.encode proof.first).length+42 ≤ u)
    (rows : ∀ row ∈ proof.rest.val, (NativeLookupRequestWire.rowCodec.encode row).length+29 ≤ u) :
    Prices calibratedProductShape proof u := by
  have small : (shapeCodec.encode calibratedProductShape).length ≤ 79 := by decide +kernel
  have reduced : ((NativeGoldPackedZeroPreflight.reducedShape calibratedProductShape).map (fun s => (shapeCodec.encode s).length)).getD 0 ≤ 160 := by
    decide +kernel
  exact prices_of_sizes calibratedProductShape proof small rfl reduced u room first rows

/-- Meter the actual monomial product ZeroCheck. The transcript bound also applies on slow field histories. -/
theorem product_cost (pp : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (vars : pp.numVariables.val = 19) (width : pp.width.val = 4) (proof : NativeGoldPackedZeroWire.Instance)
    (parent : NativeTranscript.Transcript) (fuel : ℕ) (w : World) :
    let shape := NativeGoldMonomialWire.productShape pp
    let result := (run (steps shape proof fuel (initial parent shape proof)) w).run
    let limit := parent.input.length+45*((NativeGoldPackedZeroWire.instanceCodec.encode proof).length+296)
    result.1.inner.state.transcript.input.length ≤ limit ∧
      (¬Slow result.2 w → result.2.length ≤ 3957 ∧ observationWork result.2 ≤ 3957*(limit+166)) := by
  have same := product_shape pp vars width
  have prices := prices_from_encoding calibratedProductShape proof (product_prices proof)
  dsimp only
  rw [same,run_steps]
  exact ⟨growth_from_prices calibratedProductShape proof rfl prices parent fuel w,
    ConstructedGoldPbsExternalZeroCost.cost_from_prices calibratedProductShape proof parent w fuel prices rfl rfl⟩

set_option maxRecDepth 8192 in
/-- Once the product ZeroCheck finishes, the message-shape checks impose a
constant cap on its transcript growth for every encoded proof. -/
theorem finished_growth (pp : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (vars : pp.numVariables.val = 19) (width : pp.width.val = 4) (proof : NativeGoldPackedZeroWire.Instance)
    (parent : NativeTranscript.Transcript) (fuel : ℕ) (w : World) (claims : List NativeGoldPackedZeroVerifier.Subclaim) :
    let shape := NativeGoldMonomialWire.productShape pp
    let machine := (NativeGoldSingleZeroVerifier.execute shape proof fuel (initial parent shape proof) w).1
    machine.inner.control = .finished claims → machine.inner.state.transcript.input.length ≤ parent.input.length+28215 := by
  dsimp only
  rw [product_shape pp vars width]
  intro finished
  obtain ⟨_,_,begun,_⟩ := NativeGoldSingleZeroReturned.returned _ _ _ _ _ _ finished
  obtain ⟨d,deg,count,rows⟩ := NativeGoldPackedChecks.first_checked _ _ (NativeGoldSingleZeroWire.begin_spec _ _ _ _ _ begun).2.1
  obtain ⟨info,metadata,_,tailRows⟩ := NativeGoldSingleTailGuards.guards _ _ _ _ _ _ finished
  have degrees : ((NativeGoldPackedZeroPreflight.metadata calibratedProductShape).map (fun i => (i.degree,i.tailDegree))).getD (0,0) = (14,21) := by decide +kernel
  rw [metadata] at degrees
  obtain ⟨d1,d2⟩ := Prod.mk.inj (show (info.degree,info.tailDegree) = (14,21) from degrees)
  have dAt := Option.some.inj (deg.symm.trans (NativeGoldPackedZeroPreflight.metadata_spec _ _ metadata).1)
  have small := ConstructedGoldPbsExternalNttParent.table_length proof.first 4 15 count (fun row h => by rw [(rows row h).1,dAt,d1])
  have price := product_prices proof 627 (by decide) (by omega) (fun row h => by
    have words := CheckedPcsMetadataSize.row_length row
    rw [tailRows row h,d2] at words
    omega)
  have bound := initialized_bound calibratedProductShape proof w parent fuel 627 price
  have ranks := stage_le (calibratedProductShape.numVariables.val-1) (NativeGoldSingleZeroVerifier.execute calibratedProductShape proof fuel (initial parent calibratedProductShape proof) w).1
  have paid := bound.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right 627 ranks) _)
  rw [show calibratedProductShape.numVariables.val = 19 from rfl] at paid
  omega

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMonomialZeroCost
