module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalTrace
public import FormalProof4FHE.HasteBoots.NativeIndexFirstReadLaw
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ClassicalGoldRoleBundle (Bundle)
open NativeBrakedownCalibration (Role height message radius columns)
open InputIndexedOracle (World Input law)
open PrivateCoinReplay (Tape)
open NativeUsizeMessage (Usize)
open MeasureTheory ProbabilityTheory
noncomputable section

/-- Either calibrated near/far column witness, chosen before a fresh request,
has conditional miss probability at most 2^-141. All tests see the same draws. -/
theorem fresh_columns_le_141 {M Test Symbol : Type} [DecidableEq Symbol] (bundle : Bundle)
    (setup : OracleProgram.Program (Deployment M)) (a : Machine) (t : Tape) (n fuel : ℕ) (world : World)
    (role : Role) (transcript : NativeTranscript.Transcript) (label : Input) (domain count : Usize)
    (valid : NativeIndexRequest.check domain count = true) (power : domain.val = 2^(height .goldilocks role))
    (quota : 544 ≤ count.val)
    (unseen : CausalStreamExposure.seen (primitivePrefix bundle setup a t n fuel world).run.2
      (NativePrequeryIndexLaw.requestInput transcript label domain count) = false)
    (raw claimed : Test → Fin (2^(height .goldilocks role)) → Symbol) (delta : ℕ)
    (distance : ∃ test, delta ≤ hammingDist (raw test) (claimed test))
    (branch : delta = PCSParameters.distance (height .goldilocks role) (message .goldilocks role) - radius .goldilocks role ∨
      delta = radius .goldilocks role + 1) :
    let past := primitivePrefix bundle setup a t n fuel
    (law[|{other | (past other).run = (past world).run}])
      {other | (NativeIndexFirstReadLaw.values (height .goldilocks role) transcript label domain count other).elim False
        (fun draw => ∀ test, ColumnOpening.Agrees (raw test) (claimed test) draw)} ≤ 1/(2 : ENNReal)^141 := by
  intro past
  rw [NativeIndexFirstReadLaw.conditional_uniform_unseen (primitive_replay bundle setup a t n fuel)
    world _ transcript label domain count valid power unseen]
  apply (ColumnOpening.shared_bound raw claimed count.val delta distance).trans
  have cap := ENNReal.coe_le_coe.mpr (NativeBrakedownCalibration.columns_le .goldilocks role count.val quota)
  rw [columns,RectangularPCSParameters.finiteColumns_coe] at cap
  have numeric : ((1/2^141 : NNReal) : ENNReal) = 1/2^141 := by norm_num
  rw [numeric] at cap
  apply le_trans _ cap
  rcases branch with rfl | rfl <;>
    simp only [Fintype.card_fin,RectangularPCSParameters.columns,PCSParameters.miss]
  · exact le_max_left _ _
  · exact le_max_right _ _

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
