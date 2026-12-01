module
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource
public import FormalProof4FHE.HasteBoots.AcceptedBatchAdaptiveCoverage
@[expose] public section

/-! Wrong openings against the allocated public-history cube are covered at
actual first reads in the same causal program. Allocation and native receipts
derive every code/radius/width and source-snapshot association used below. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpeningCoverage
open ClassicalGoldRoleBundle (Bundle Stage)
open ConstructedGoldArithmeticCalibration (role)
open ConstructedGoldNativeOpening (context origin target PublicWrong)
open NativeRootMessage (Digest)
open NativeGoldBatchPcsProgram (Prepared Scheduler)
noncomputable section

/-- The conclusion is a disjunction of the real raw authentication, early
receipt, adaptive field, and ordered-column events of this same program.
It contains no externally supplied source or challenge-distribution identity. -/
theorem accepted_public_wrong_covered {A Memory : Type}
    (bundle : Bundle) (stage : Stage) (runtime : NativeGoldBatchPcsProgram.Context)
    (program : OracleProgram.Program A) (world : InputIndexedOracle.World) (dummy : Digest)
    (work : Prepared) (choose : Scheduler Memory) (verifierFuel : ℕ) (memory : Memory)
    (decoded : NativeGoldBatchChallengeLink.View)
    (parsed : NativeGoldBatchChallengeLink.parse (NativeGoldBatchColumnRequestLaw.input
      (context bundle stage runtime) work world) = some decoded)
    (responseFits : (NativeGoldBatchResponseBinding.payload runtime.opening).length < TranscriptFrame.lengthLimit)
    (accepted : NativeGoldBatchAnySourceRisk.Accepted world (OracleProgram.run program world).run.2
      (context bundle stage runtime) choose verifierFuel memory work)
    (wrong : ∃ prepared, PublicWrong bundle stage runtime dummy world work prepared
      (OracleProgram.run program world).run.2) :
    AcceptedBatchAdaptiveCoverage.Covered program world dummy (context bundle stage runtime)
      (origin bundle stage runtime) (role stage) := by
  obtain ⟨prepared,different⟩ := wrong
  have falseClaim := ConstructedGoldNativeOpening.public_wrong_implies_falseClaim
    bundle stage runtime dummy world work prepared accepted.1 responseFits decoded parsed
    (OracleProgram.run program world).run.2 different
  exact AcceptedBatchAdaptiveCoverage.accepted_coverage program world dummy (context bundle stage runtime)
    work (origin bundle stage runtime) (role stage) (target bundle stage runtime).compatible choose verifierFuel memory
    decoded parsed responseFits accepted falseClaim

end
end FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpeningCoverage
