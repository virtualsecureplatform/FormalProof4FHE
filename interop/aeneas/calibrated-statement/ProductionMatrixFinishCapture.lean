namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std

/-- The composed claim finish runs the live table guard and uses the
extracted matrix updates for every step of the suffix traversal. -/
theorem extracted_matrix_finish_claim_exact {C : Type} (target : System.Platform.numBits = 64)
    (copyStep : core.marker.Copy Unit) :
    type_of% (@extracted_finish_claim_exact C target statement.packed_table_validation
      (packed_table_validation_of_model target)
      (fun copy => productionMatrixFoldCallback copy copyStep)
      (fun copy => production_matrix_fold_suffix_of_model copy copyStep)) :=
  @extracted_finish_claim_exact C target statement.packed_table_validation
    (packed_table_validation_of_model target)
    (fun copy => productionMatrixFoldCallback copy copyStep)
    (fun copy => production_matrix_fold_suffix_of_model copy copyStep)

end HasteBootsExtractedStatement
