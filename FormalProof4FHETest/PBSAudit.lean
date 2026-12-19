import FormalProof4FHETest.PBSProbability
import FormalProof4FHETest.PBSMoments
import FormalProof4FHETest.PBSNormal
import FormalProof4FHETest.PBSStock
import Lean.Util.CollectAxioms

/-! Check the transitive axiom dependencies of the PBS results.
An accidental proof hole or native decision axiom fails the build. -/

open Lean
open FormalProof4FHE.TFHE.PBSCheck
open FormalProof4FHETest.PBSProbability
open Tail.Words.Fourier.Stockham

run_cmd do
  let names := [
    ``FormalProof4FHE.TFHE.PBSCheck.sound,
    ``FormalProof4FHE.TFHE.GLNoise.ddKeySwitchNoise,
    ``Tail.Primitive.Gates.Renew.circuit40,
    ``Tail.Primitive.Gates.Renew.circuit_iff,
    ``Tail.Primitive.Gates.Renew.first_eq,
    ``Tail.Primitive.Gates.Renew.second_eq,
    ``Tail.Primitive.Gates.Renew.recover,
    ``Tail.Primitive.Gates.Renew.sampled40,
    ``Tail.Primitive.Gates.Renew.consecutive,
    ``Tail.Primitive.Gates.Renew.next_bound,
    ``Tail.Primitive.Gates.Renew.sharedFixed,
    ``Tail.Primitive.Gates.Renew.sharedFeedback,
    ``Tail.Primitive.Gates.Renew.reused_conditional,
    ``Tail.Primitive.Gates.Renew.same_key,
    ``Tail.Primitive.Gates.Renew.reused_first,
    ``Tail.Primitive.Gates.Renew.step,
    ``Tail.Primitive.Gates.Renew.carry,
    ``Tail.Primitive.Gates.Renew.mode_source,
    ``Tail.Primitive.Gates.Renew.shifted_rows,
    ``Tail.Primitive.Gates.Renew.address_ok,
    ``Tail.Primitive.Gates.Renew.signed_tail,
    ``Tail.Primitive.Gates.Renew.terms,
    ``Tail.Primitive.Gates.Renew.mgf,
    ``Tail.Primitive.Gates.Renew.single_law,
    ``Tail.Primitive.Gates.jointNandXor40, ``Tail.Primitive.Gates.jointOutput41,
    ``Tail.Primitive.Gates.universal40, ``Tail.Primitive.Gates.all_source,
    ``Tail.Primitive.Gates.keyPair40, ``Tail.Primitive.Gates.keyOutput,
    ``Tail.Primitive.Gates.fixedPhase_eq, ``Tail.Primitive.Gates.outsideAt_iff,
    ``Tail.Primitive.Energy.capped, ``Tail.Primitive.Energy.row_tail256,
    ``Tail.Primitive.Trial.body_energy45, ``Tail.Primitive.Trial.mask_energy45,
    ``Tail.Primitive.Body.advance_spreads, ``Tail.Primitive.secret_image,
    ``Tail.Primitive.Gates.tightNandXor40, ``Tail.Primitive.Gates.tightOutput41,
    ``Tail.Primitive.Gates.fixedEnergy40, ``Tail.Primitive.Gates.energy_source,
    ``Tail.Primitive.Gates.outside_iff, ``Tail.Primitive.Exact.probability,
    ``Tail.Primitive.Exact.joint, ``Tail.Primitive.Exact.checks, ``Tail.Primitive.Exact.key_tail,
    ``Tail.Primitive.mask_image_fine, ``Tail.Primitive.Spreads.flat,
    ``Tail.Primitive.Trial.energy_tail, ``Tail.Primitive.Energy.row_tail,
    ``Tail.Primitive.Energy.total, ``Tail.Primitive.Energy.controlled,
    ``Tail.Primitive.Energy.process, ``Tail.Primitive.Energy.fresh,
    ``Tail.Primitive.Gates.nand40, ``Tail.Primitive.Gates.xor40, ``Tail.Primitive.Gates.output40,
    ``Tail.Primitive.Gates.output41, ``Tail.Primitive.Gates.stock41, ``Tail.Primitive.Gates.source41,
    ``Tail.Primitive.Gates.pair40, ``Tail.Primitive.Gates.nandXor40,
    ``Tail.Primitive.Gates.stock40, ``Tail.Primitive.Gates.stockExperiment_prob,
    ``Tail.Primitive.Gates.primitive40, ``Tail.Primitive.Gates.product40,
    ``Tail.Primitive.Gates.assemble_law, ``Tail.Primitive.Gates.low_uniform,
    ``Tail.Primitive.Gates.encrypt_phase, ``Tail.Primitive.Gates.input_body,
    ``Tail.Primitive.Gates.rowAt_index, ``Tail.Primitive.Gates.rowIndex_at, ``Tail.Primitive.Gates.row_order,
    ``Tail.Primitive.Gates.switchLow_eq, ``Tail.Primitive.Gates.rotate_eq, ``Tail.Primitive.Gates.evaluate_eq,
    ``Tail.Primitive.Gates.run_eq, ``Tail.Primitive.Gates.output_eq, ``Tail.Primitive.Gates.within_iff,
    ``Tail.Primitive.key_tail, ``Tail.Primitive.FitsKey.bounded, ``Tail.Primitive.Trial.projection_at,
    ``Tail.Projected.stock_caps, ``Tail.Projected.stock_accuracy, ``Tail.Projected.rows_at,
    ``Tail.Primitive.stock40, ``Tail.Primitive.boolean40, ``Tail.Primitive.stockExperiment_prob,
    ``Tail.Primitive.primitive40, ``Tail.Primitive.product40, ``Tail.Primitive.ideal40,
    ``Tail.Primitive.refresh40, ``Tail.Primitive.mixture40, ``Tail.Primitive.independent,
    ``Tail.Primitive.MaskSource.joint, ``Tail.Primitive.prefix_uniform, ``Tail.Primitive.prefix_tail,
    ``Tail.Primitive.mask_image, ``Tail.Primitive.advance_spreads, ``Tail.Primitive.advance_idle,
    ``Tail.Primitive.Spreads.mgf, ``Tail.Primitive.Spreads.near, ``Tail.Primitive.Trial.two_sides,
    ``Tail.Primitive.projection_tail, ``Tail.Projected.random_of_bounds,
    ``Tail.Projected.paired40, ``Tail.Projected.PairLaw.moments, ``Tail.Projected.first_mask,
    ``Tail.Projected.PairLaw.ofReflection, ``Tail.Projected.reflect_rounding,
    ``Tail.Projected.stock40, ``Tail.Projected.fixed41, ``Tail.Projected.Moments.ofConditional,
    ``Tail.Projected.mask_tail, ``Tail.Projected.safe, ``Tail.Projected.concentration,
    ``Normal.sound, ``Normal.batch_sound, ``Normal.Envelope.of_normal,
    ``Normal.before_variance, ``Normal.after_variance, ``Normal.gaussian_tail,
    ``Reference.rounding_moment, ``Reference.digit_moment,
    ``Reference.switching_variance, ``Reference.address_continuous,
    ``Reference.address_discrete, ``Reference.cmux_variance,
    ``Reference.switching_mse, ``Reference.address_mse, ``Reference.shared_cmux_mse,
    ``stock40, ``extraRows40, ``withinRange40, ``freshExtraRows40, ``freshSteps40,
    ``tableSteps40, ``run40, ``stockRun40, ``exact40, ``ideal40, ``numeric40, ``fft40, ``lookup40,
    ``local40, ``Tail.Words.Fourier.Stockham.Local.accurate, ``Tail.Words.Fourier.Stockham.Call.range,
    ``componentRange40, ``bothChangesNecessary, ``fixedBaseCounts,
    ``Tail.Search.accepted, ``Sizing.smallest40, ``Sizing.noMatch40,
    ``Sizing.nearestSelected40, ``Sizing.lower40, ``nearest40, ``nearestGate40,
    ``Sizing.restoredSelected40, ``Sizing.restoredSmallest40, ``restored40,
    ``Tail.Search.Goal.sign_ok, ``Tail.goal_limits_iff, ``Tail.Words.Within.sign,
    ``Tail.Words.renewalInput, ``Tail.Words.Native.restores, ``Tail.Words.Native.restores_gate,
    ``Tail.Words.Native.process_eq, ``Tail.Words.Native.phase_combined,
    ``Tail.Words.batch, ``Tail.Words.batch_budget, ``Tail.Words.sequence_bound,
    ``Tail.Words.Native.fixedBatch, ``Tail.Words.Native.program,
    ``Tail.Words.Native.ValidRegisters.decode, ``program40, ``Sizing.sequenceSelected50,
    ``table40, ``tableGate40, ``Twiddles.accurate, ``Roots.table_good, ``Roots.seed_error,
    ``word40, ``wordGate40, ``wordHalves40, ``Tail.Words.Native.execute_eq,
    ``sampled40, ``discrete40, ``Tail.Mass.estimate, ``Tail.Mass.law_prob, ``Tail.Mass.moment_bound,
    ``source40, ``Tail.Words.WordSource.joint, ``Tail.Words.WordSource.randomSetup,
    ``Tail.Words.mass_word_law, ``Tail.Words.grid_word,
    ``Tail.Words.Fourier.Library.withMeanLaws, ``Tail.Words.Gate.combination,
    ``Tail.Words.Native.lookup, ``Tail.Words.Native.correction_le, ``Tail.Words.Native.body_fits,
    ``Arithmetic.lanes, ``nearest_even, ``raw_low, ``rawBits_value, ``Twiddles.decode,
    ``gateInput, ``gate40, ``Tail.Words.Gate.combined_body, ``input40WithBackend,
    ``Tail.Words.Fourier.Library.withMeans, ``Tail.Words.refreshWindow,
    ``Tail.Words.Fourier.Library.lookup, ``Tail.Words.halves_windows,
    ``Tail.Words.soundMeanLookup, ``Tail.Words.result_measurable,
    ``Tail.Words.backend_le, ``Tail.Words.active_slot_lt, ``Tail.Words.rowWeight_le,
    ``Tail.Words.cmuxStep_skip, ``Tail.sampleWord_phase]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    for a in ← collectAxioms n do
      unless allowed.contains a do
        throwError "PBS theorem {n} uses unexpected axiom {a}"
  logInfo m!"Checked {names.length} PBS results. Allowed axioms are {allowed}."
