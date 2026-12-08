module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsEndpointMismatch
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorChallengeLayout
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsEndpointRoots
open NativeGoldAccumulatorEndpointValues
open NativeGoldAccumulatorArithmeticMiss (Flat)
open NativeGoldNttRelationSampling (Draw)
open NativeGoldCoefficientsQuery (Pair)
open NativeGoldTailSource (fold step)
open NativeFields (Goldilocks goldilocksModulus)
open NativeGoldNttCompressionRounds (polynomial)
open NativeGoldNttCompressionLayout (Drawn)
open OracleProgram (run)
noncomputable section

/-- At the half draw, removing the intervening row draws recovers the same
coefficient prefix used by the endpoint interpolant. -/
theorem prefix_location {α : Type} (front middle : List α) (last entry : α) (i : ℕ)
    (found : (front ++ [last])[i]? = some entry) :
    ∃ j, (front ++ middle ++ [last])[j]? = some entry ∧
      ((front ++ middle ++ [last]).take j).take front.length = (front ++ [last]).take i ∧
      (j = i ∧ i < front.length ∨ j = front.length + middle.length ∧ i = front.length) := by
  by_cases early : i < front.length
  · refine ⟨i,?_,?_,Or.inl ⟨rfl,early⟩⟩
    · rw [List.getElem?_append_left early] at found
      rw [List.append_assoc,List.getElem?_append_left early,found]
    · rw [List.take_take,Nat.min_eq_right early.le,List.append_assoc,
        List.take_append_of_le_length early.le,List.take_append_of_le_length early.le]
  · have fits := (List.getElem?_eq_some_iff.mp found).1
    simp only [List.length_append,List.length_singleton] at fits
    have same : i = front.length := by omega
    subst i
    rw [List.getElem?_append_right (by omega),Nat.sub_self,List.getElem?_cons_zero] at found
    cases Option.some.inj found
    refine ⟨(front++middle).length,?_,?_,Or.inr ⟨List.length_append,rfl⟩⟩
    · rw [List.getElem?_append_right (by omega),Nat.sub_self,List.getElem?_cons_zero]
    · rw [List.take_left,List.take_left,List.take_left]

/-- If the accepted row fold agrees with a different public ciphertext, one
of the eight coefficient draws or the half draw supplied four roots. -/
theorem observed_roots {M : Type} (ctx : NativeGoldAccumulatorProgram.Context)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (work : NativeGoldAccumulatorProgram.Prepared) (result : NativeGoldNttRelationOpenings.Result M)
    (verified : (run (NativeGoldAccumulatorProgram.program ctx choose memory) world).run.1 = .verification work result)
    (width : work.queries.bound.first.parameters.width.val = 4)
    (front middle : List (Draw × Pair)) (last : Draw × Pair)
    (layout : work.queries.compression.entries = front ++ middle ++ [last]) (size : front.length = 8)
    (source : Flat) (row : ℕ) (endpoint : NativeLookupRequestWire.Row)
    (different : ConstructedGoldPbsBlindSplit.poly source row ≠ fun half i =>
      NativeFieldRepresentation.goldValue (endpoint.val.getD (NativeGoldKeySwitchMeaning.address 1024 half i) 0))
    (equal : step 4 last.2 (fun half => fold 4 (front.map Prod.snd) source (1024*half+row)) 0 =
      endpointFold endpoint (work.queries.compression.entries.map Prod.snd) last.2) :
    let selected := front ++ [last]
    let pairs := selected.map Prod.snd
    let table := rowSlice source row-publicSlice endpoint
    let nodes := NativePackedInterpolation.nodes goldilocksModulus (by decide : 2*4 ≤ goldilocksModulus)
    ∃ index entry, selected[index]? = some entry ∧
      Drawn world entry.1 (run (NativeGoldAccumulatorProgram.program ctx choose memory) world).run.2 ∧
      let poly := polynomial nodes (pairs.length-index-1) (fold 4 (pairs.take index) table)
      poly ≠ 0 ∧ poly.natDegree ≤ 7 ∧ ∀ lane : Fin 4,
        poly.eval ((entry.1.state.values[lane.val]?.getD 0 : ℕ) : Goldilocks) = 0 := by
  have sampled : ∀ e ∈ front ++ [last], e ∈ work.queries.compression.entries := by
    intro e he
    rw [layout,List.mem_append,List.mem_append]
    exact (List.mem_append.mp he).elim (fun h => Or.inl (Or.inl h)) Or.inr
  apply NativeGoldAccumulatorChallengeLayout.selected_table_roots ctx choose memory world work result
    verified width (front ++ [last]) sampled (rowSlice source row-publicSlice endpoint)
  · simpa [size] using ConstructedGoldPbsEndpointMismatch.mismatch source row endpoint different
  · simp only [layout,List.map_append,List.map_cons,List.map_nil] at equal ⊢
    exact endpoint_residual_zero source row endpoint _ _ _ (by simpa using size) equal


end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsEndpointRoots
