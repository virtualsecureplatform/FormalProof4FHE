namespace HasteBootsExtractedStatement

/-- Interpret the NTT batch callback finish through the extracted Rust loop. -/
def productionNttBatchFinisher : NttBatchFinisher where
  run := productionBatchGroupedFinish
  run_eq := by
    funext queries responses values count copy width cols workers
    exact production_batch_grouped_finish_exact queries responses values count copy width cols workers

/-- The decoded entry child has the verified NTT verdict when both reached
batch callbacks supply the production grouping and finish return. -/
theorem prepared_ntt_production_opening_tail_from_entry_child {E F M : Type} :
    type_of% (@prepared_ntt_opening_tail_from_entry_child E F M productionNttBatchFinisher) :=
  @prepared_ntt_opening_tail_from_entry_child E F M productionNttBatchFinisher

end HasteBootsExtractedStatement
