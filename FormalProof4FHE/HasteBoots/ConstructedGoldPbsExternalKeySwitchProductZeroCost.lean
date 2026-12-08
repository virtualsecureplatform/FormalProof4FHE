module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroCost
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchNttCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttParent
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroGrowth
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchProductZeroCost
open NativeGoldPackedShape (Shape shapeCodec)
open NativeGoldSingleZeroVerifier (steps initial run_steps)
open ConstructedGoldPbsExternalZeroGrowth
open ConstructedGoldPbsExternalRetryRisk (Slow)
open ConstructedGoldPbsExternalVerifier (observationWork)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

/-- Thirteen ordered digit/key products and the final output factor. -/
def calibratedProductShape : Shape := ⟨9,4,27,⟨List.ofFn (NativeGoldPbsHadamardShape.pairTerm 13 (by decide)) ++
  [NativeGoldPbsHadamardShape.outputTerm 13 (by decide)],by decide⟩⟩

set_option maxRecDepth 8192 in
theorem product_shape (input : NativeGoldKeySwitchWire.Input) (digits : NativeUsizeMessage.Usize) (count : digits.val = 13)
    (b : ClassicalGoldRoleBundle.Bundle) (i : ConstructedGoldPbsExternalKeySwitchBindingCost.Inputs b input) :
    NativeGoldKeySwitchWire.productShape input digits = some calibratedProductShape := by
  have role : input.parameters 1 = ClassicalGoldRoleBundle.parameters b .finalInput := i.roles 1
  have geo := ClassicalGoldRoleBundle.stage_geometry b .finalInput
  have vars : (input.parameters 1).numVariables = 9 := Fin.ext (role ▸ geo.1)
  have width : (input.parameters 1).width = 4 := Fin.ext (role ▸ geo.2.1)
  rw [show digits = 13 from Fin.ext count]
  unfold NativeGoldKeySwitchWire.productShape
  rw [vars,width]
  rfl

private theorem product_prices (proof : NativeGoldPackedZeroWire.Instance) (u : ℕ) (room : 296 ≤ u)
    (first : (NativeGoldPackedZeroWire.firstCodec.encode proof.first).length+42 ≤ u)
    (rows : ∀ row ∈ proof.rest.val, (NativeLookupRequestWire.rowCodec.encode row).length+29 ≤ u) :
    Prices calibratedProductShape proof u := by
  have small : (shapeCodec.encode calibratedProductShape).length ≤ 79 := by decide +kernel
  have reduced : ((NativeGoldPackedZeroPreflight.reducedShape calibratedProductShape).map (fun s => (shapeCodec.encode s).length)).getD 0 ≤ 160 := by
    decide +kernel
  exact prices_of_sizes calibratedProductShape proof small rfl reduced u room first rows

/-- The product reached by the byte verifier has an unconditional transcript growth
bound, including on a partial field-sampling history. -/
theorem growth {M : Type} (ctx : NativeGoldKeySwitchPrefix.Context) (b : ClassicalGoldRoleBundle.Bundle)
    (i : ConstructedGoldPbsExternalKeySwitchBindingCost.Inputs b ctx.input) (prep : NativeGoldKeySwitchPrefix.Prepared M)
    (digits : prep.bound.digits.val = 13) (ntt : NativeGoldPbsNttLoop.Progress M) (relation : NativeGoldRelationVerification.Context)
    (built : NativeGoldKeySwitchPrefix.productContext ctx prep ntt = some relation)
    (parent : NativeTranscript.Transcript) (w : World) :
    let proof := relation.proof.zero
    let machine := (NativeGoldSingleZeroVerifier.execute relation.shape proof relation.zeroFuel
      (initial parent relation.shape proof) w).1
    machine.inner.state.transcript.input.length ≤ parent.input.length+25*((NativeGoldPackedZeroWire.instanceCodec.encode proof).length+296) := by
  have same := (NativeGoldKeySwitchPrefix.productContext_spec _ _ _ _ built).1
  rw [product_shape ctx.input prep.bound.digits digits b i] at same
  rw [←Option.some.inj same]
  dsimp only
  let proof := relation.proof.zero
  have price := prices_from_encoding calibratedProductShape proof (product_prices proof)
  have bound := initialized_bound calibratedProductShape proof w parent relation.zeroFuel _ price
  have h := bound.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (stage_le _ _)) _)
  change _ ≤ parent.input.length+_+(8+2*(9-1))*_ at h
  have arithmetic (P U : ℕ) : P+U+24*U = P+25*U := by omega
  exact h.trans_eq (arithmetic _ _)

/-- The final-key product ZeroCheck, including rejection and partial runs, charged to
the actual encoded certificate and its entry transcript. -/
theorem zero_cost {M : Type} (ctx : NativeGoldKeySwitchPrefix.Context) (b : ClassicalGoldRoleBundle.Bundle)
    (i : ConstructedGoldPbsExternalKeySwitchBindingCost.Inputs b ctx.input) (prep : NativeGoldKeySwitchPrefix.Prepared M)
    (digits : prep.bound.digits.val = 13) (ntt : NativeGoldPbsNttLoop.Progress M) (relation : NativeGoldRelationVerification.Context)
    (built : NativeGoldKeySwitchPrefix.productContext ctx prep ntt = some relation)
    (parent : NativeTranscript.Transcript) (w : World) :
    let proof := relation.proof.zero
    let log := (run (steps relation.shape proof relation.zeroFuel (initial parent relation.shape proof)) w).run.2
    ¬Slow log w → log.length ≤ 3957 ∧ observationWork log ≤
      3957*(parent.input.length+45*((NativeGoldPackedZeroWire.instanceCodec.encode proof).length+296)+166) := by
  have same := (NativeGoldKeySwitchPrefix.productContext_spec _ _ _ _ built).1
  rw [product_shape ctx.input prep.bound.digits digits b i] at same
  rw [←Option.some.inj same]
  dsimp only
  rw [run_steps]
  let proof := relation.proof.zero
  have price := prices_from_encoding calibratedProductShape proof (product_prices proof)
  exact ConstructedGoldPbsExternalZeroCost.cost_from_prices_le calibratedProductShape proof parent w relation.zeroFuel price (by decide) rfl

set_option maxRecDepth 8192 in
theorem finished_growth (proof : NativeGoldPackedZeroWire.Instance) (parent : NativeTranscript.Transcript)
    (w : World) (fuel : ℕ) (claims : List NativeGoldPackedZeroVerifier.Subclaim) :
    let machine := (NativeGoldSingleZeroVerifier.execute calibratedProductShape proof fuel (initial parent calibratedProductShape proof) w).1
    machine.inner.control = .finished claims → machine.inner.state.transcript.input.length ≤ parent.input.length+15675 := by
  dsimp only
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
  rw [show calibratedProductShape.numVariables.val = 9 from rfl] at paid
  omega

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchProductZeroCost
