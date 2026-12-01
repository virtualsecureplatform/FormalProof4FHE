module
public import FormalProof4FHE.HasteBoots.OracleHistoryComposition
@[expose] public section

/-! Average posterior upper bounds for arbitrary analysis events. The real
countable history fibers form a measurable partition; only an outer-measure
union bound is used for the event, with no event measurability premise. -/
namespace FormalProof4FHE.HasteBoots.OracleHistoryOuterBound
open InputIndexedOracle (World law)
open NativeTranscript (Execution Observation)
open OracleHistoryCharge (Histories fiber)
open MeasureTheory ProbabilityTheory
noncomputable section

theorem average {A : Type} {past : World → Execution A} (replay : ObservationReplay.Replayable past)
    (event : Set World) (risk : A × List Observation → ENNReal)
    (bound : ∀ world, (law[|{other | (past other).run = (past world).run}]) event ≤ risk (past world).run) :
    law event ≤ ∫⁻ world, risk (past world).run ∂law := by
  let := OracleHistoryCharge.histories_countable replay
  have covered : event = ⋃ history : Histories past, fiber past history ∩ event := by
    ext world
    simp only [Set.mem_iUnion,Set.mem_inter_iff]
    exact ⟨fun member => ⟨⟨(past world).run,⟨world,rfl⟩⟩,rfl,member⟩,fun ⟨_,_,member⟩ => member⟩
  have localBound (history : Histories past) : law (fiber past history ∩ event) ≤ law (fiber past history) * risk history.val := by
    obtain ⟨world,packet⟩ := history.property
    have conditional : (law[|fiber past history]) event ≤ risk history.val := by
      unfold fiber
      rw [←packet]
      exact bound world
    calc
      law (fiber past history ∩ event) = (law[|fiber past history]) event * law (fiber past history) :=
        (cond_mul_eq_inter (OracleHistoryCharge.fiber_measurable replay history) event law).symm
      _ ≤ risk history.val * law (fiber past history) := mul_le_mul_left conditional _
      _ = _ := mul_comm _ _
  have integral (history : Histories past) :
      (∫⁻ world, risk (past world).run ∂law.restrict (fiber past history)) = law (fiber past history) * risk history.val := by
    calc
      _ = ∫⁻ _, risk history.val ∂law.restrict (fiber past history) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (OracleHistoryCharge.fiber_measurable replay history)] with world same
        exact congrArg risk same
      _ = _ := by simp only [lintegral_const,Measure.restrict_apply_univ,mul_comm]
  calc
    law event = law (⋃ history : Histories past, fiber past history ∩ event) := congrArg law covered
    _ ≤ ∑' history : Histories past, law (fiber past history ∩ event) := measure_iUnion_le _
    _ ≤ ∑' history : Histories past, law (fiber past history) * risk history.val := ENNReal.tsum_le_tsum localBound
    _ = ∑' history : Histories past, ∫⁻ world, risk (past world).run ∂law.restrict (fiber past history) :=
      tsum_congr (fun history => (integral history).symm)
    _ = _ := by rw [←lintegral_sum_measure,←OracleHistoryCharge.law_sum_fibers replay]

end
end FormalProof4FHE.HasteBoots.OracleHistoryOuterBound
