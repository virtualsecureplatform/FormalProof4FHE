module
public import FormalProof4FHE.HasteBoots.NativeGoldNttCompressionRounds
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram
public import FormalProof4FHE.HasteBoots.NativeGoldNttCompressionLayout
@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeGoldAccumulatorChallengeLayout
open NativeGoldNttCompressionLayout (block encodeMany_append drawn after_input Drawn entry_pair)
open NativeGoldNttRelationSampling (Draw Compression Result Checked sample step step_spec)
open NativeGoldAccumulatorSampling (Trace request)
open NativeGoldCoefficientsQuery (Pair)
open NativeUsizeMessage (Usize)
open NativeTranscript (Observation)
open TranscriptFrame (encodeMany)
open InputIndexedOracle (World)
open NativeFields (Goldilocks goldilocksModulus)
open OracleProgram (run)
noncomputable section

def laneLabel := NativeTranscript.utf8 "accumulator independent lane challenges"

/-- Every completed draw extends its predecessor by its request and receipt frames. -/
theorem chain {width : Usize} {fuel : ℕ} {world : World} {count : ℕ} {before : Compression}
    {result : Result} {log : List Observation} (trace : Trace width fuel world count before result log)
    (after : Compression) (done : result = .done after) :
    ∃ suffix : List (Draw × Pair), after.entries = before.entries ++ suffix ∧ suffix.length = count ∧
      ∀ index entry, suffix[index]? = some entry →
        entry.1.request.label = laneLabel ∧ entry.1.request.count = width ∧ Checked fuel world entry ∧
        entry.1.request.before.input = before.parent.input ++
          encodeMany ((suffix.take index).flatMap (block world laneLabel width.val)) ∧
        (run (sample fuel entry.1.request) world).run.2.Sublist log := by
  induction trace with
  | done progress =>
    cases done
    refine ⟨[],by simp,rfl,?_⟩
    intro index entry found
    simp only [List.getElem?_nil] at found
    cases found
  | stopped remaining progress status log executed result stopped =>
    cases computed : step progress (request width progress.parent) status <;> simp_all
  | passed remaining progress next status log later result executed advanced tail ih =>
    obtain ⟨state,parent,pair,statusAt,paired,same⟩ := step_spec progress next _ status advanced
    have collected := (congrArg Prod.fst executed).trans statusAt
    obtain ⟨suffix,entries,length,facts⟩ := ih done
    subst next
    have bytes := after_input (drawn fuel world ⟨request width progress.parent,state,parent⟩ collected)
    refine ⟨(⟨request width progress.parent,state,parent⟩,pair)::suffix,?_,?_,?_⟩
    · rw [entries]
      simp only [List.append_assoc,List.singleton_append]
    · simp only [List.length_cons,length]
    · intro index entry found
      cases index with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at found
        subst found
        refine ⟨rfl,rfl,⟨collected,paired⟩,?_,?_⟩
        · simp only [List.take_zero,List.flatMap_nil,TranscriptFrame.encodeMany,List.append_nil]
          rfl
        · rw [show (run (sample fuel (request width progress.parent)) world).run.2 = log from
            congrArg Prod.snd executed]
          exact List.sublist_append_left _ _
      | succ index =>
        rw [List.getElem?_cons_succ] at found
        obtain ⟨label,count,checked,input,observed⟩ := facts index entry found
        refine ⟨label,count,checked,?_,observed.trans (List.sublist_append_right _ _)⟩
        rw [input,List.take_succ_cons,List.flatMap_cons,encodeMany_append,← List.append_assoc]
        exact congrArg (· ++ _) bytes


/-- Each compression matrix in a verified accumulator comes from the four
canonical lane values at its ordered transcript prefix. The full verifier
log contains the collector observations and the receipt for this draw. -/
theorem verified_pair {Memory : Type} (ctx : NativeGoldAccumulatorProgram.Context)
    (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : NativeGoldAccumulatorProgram.Prepared) (result : NativeGoldNttRelationOpenings.Result Memory)
    (verified : (run (NativeGoldAccumulatorProgram.program ctx choose memory) world).run.1 = .verification work result)
    (width : work.queries.bound.first.parameters.width.val = 4)
    (index : ℕ) (entry : Draw × Pair) (found : work.queries.compression.entries[index]? = some entry) :
    entry.1.request.before.input = work.queries.bound.parent.input ++
      encodeMany ((work.queries.compression.entries.take index).flatMap (block world laneLabel 4)) ∧
    Drawn world entry.1 (run (NativeGoldAccumulatorProgram.program ctx choose memory) world).run.2 ∧
    NativeGoldPackedMeaning.pairValue 4 entry.2 =
      PackedSumcheckRound.challengePair (NativePackedInterpolation.nodes goldilocksModulus
        (by decide : 2*4 ≤ goldilocksModulus)) (fun lane : Fin 4 =>
          ((entry.1.state.values[lane.val]?.getD 0 : ℕ) : Goldilocks)) := by
  have origin := NativeGoldAccumulatorProgram.program_origin ctx choose memory world work result verified
  have trace := NativeGoldAccumulatorSampling.compress_trace work.queries.bound.first.parameters.width ctx.fieldFuel
    work.queries.bound.first.parameters.numVariables.val ⟨work.queries.bound.parent,[]⟩ world
  obtain ⟨suffix,entries,_,facts⟩ := chain trace work.queries.compression origin.sampled
  simp only [List.nil_append] at entries
  rw [entries] at found ⊢
  obtain ⟨_,count,checked,input,observed⟩ := facts index entry found
  rw [width] at input
  have full := NativeGoldAccumulatorProgram.program_log ctx choose memory world work result verified
  have drawnHere := drawn ctx.fieldFuel world entry.1 checked.1
  refine ⟨input,drawnHere.mono ?_,(entry_pair checked drawnHere 4 (by rw [count,width]) (by decide) (by decide)).2⟩
  rw [full]
  exact observed.trans ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _))

/-- Each earlier draw contributes a nonempty encoded block. -/
private theorem prefix_shorter (world : World) (width : ℕ) (entries : List (Draw × Pair))
    (i j : ℕ) (earlier : i < j) (fits : j ≤ entries.length) :
    (encodeMany ((entries.take i).flatMap (block world laneLabel width))).length <
      (encodeMany ((entries.take j).flatMap (block world laneLabel width))).length := by
  have next (k : ℕ) (inside : k < entries.length) :
      (encodeMany ((entries.take k).flatMap (block world laneLabel width))).length <
      (encodeMany ((entries.take (k+1)).flatMap (block world laneLabel width))).length := by
    rw [List.take_succ_eq_append_getElem inside, List.flatMap_append, encodeMany_append, List.length_append]
    simp [block, NativeGoldNttCompressionLayout.header, encodeMany, TranscriptFrame.encode_length]
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases same : i = j
    · subst i
      exact next j (by omega)
    · exact (ih (by omega) (by omega)).trans (next j (by omega))

/-- Distinct positions in one completed native compression use distinct
oracle stream keys, including when their returned lane values coincide. -/
theorem distinct_streams {width : Usize} {fuel count : ℕ} {world : World}
    {parent : NativeTranscript.Transcript} {after : Compression} {log : List Observation}
    (trace : Trace width fuel world count ⟨parent,[]⟩ (.done after) log)
    (i j : ℕ) (earlier : i < j) (first second : Draw × Pair)
    (firstAt : after.entries[i]? = some first) (secondAt : after.entries[j]? = some second) :
    first.1.state.phase.pending.input ≠ second.1.state.phase.pending.input := by
  obtain ⟨entries,same,_,facts⟩ := chain trace after rfl
  simp only [List.nil_append] at same
  rw [same] at firstAt secondAt
  obtain ⟨l₁,c₁,h₁,p₁,_⟩ := facts i first firstAt
  obtain ⟨l₂,c₂,h₂,p₂,_⟩ := facts j second secondAt
  have fits : j < entries.length := (List.getElem?_eq_some_iff.mp secondAt).1
  have shorter := prefix_shorter world width.val entries i j earlier fits.le
  intro equal
  rw [(drawn fuel world first.1 h₁.1).pending,(drawn fuel world second.1 h₂.1).pending,
    NativeGoldNttCompressionLayout.pending_input,NativeGoldNttCompressionLayout.pending_input,
    p₁,p₂,l₁,l₂,c₁,c₂] at equal
  have lengths := congrArg List.length equal
  simp only [List.length_append] at lengths
  omega

open NativeGoldTailSource (fold)
open NativeGoldNttCompressionRounds (polynomial)

/-- If a nonzero table folds to zero under the actual sampled matrices, one
observed stream returned four roots of the interpolant of the prefix table. -/
theorem selected_table_roots {Memory : Type} (ctx : NativeGoldAccumulatorProgram.Context)
    (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : NativeGoldAccumulatorProgram.Prepared) (result : NativeGoldNttRelationOpenings.Result Memory)
    (verified : (run (NativeGoldAccumulatorProgram.program ctx choose memory) world).run.1 = .verification work result)
    (width : work.queries.bound.first.parameters.width.val = 4)
    (entries : List (Draw × Pair)) (sampled : ∀ e ∈ entries, e ∈ work.queries.compression.entries)
    (table : ℕ → Fin 4 → Goldilocks) :
    let pairs := entries.map Prod.snd
    let nodes := NativePackedInterpolation.nodes goldilocksModulus (by decide : 2*4 ≤ goldilocksModulus)
    (∃ cell, cell < 2^pairs.length ∧ table cell ≠ 0) → fold 4 pairs table 0 = 0 →
    ∃ index entry, entries[index]? = some entry ∧
      Drawn world entry.1 (run (NativeGoldAccumulatorProgram.program ctx choose memory) world).run.2 ∧
      let poly := polynomial nodes (pairs.length-index-1) (fold 4 (pairs.take index) table)
      poly ≠ 0 ∧ poly.natDegree ≤ 7 ∧ ∀ lane : Fin 4,
        poly.eval ((entry.1.state.values[lane.val]?.getD 0 : ℕ) : Goldilocks) = 0 := by
  intro pairs nodes nonzero missed
  obtain ⟨index,bound,before,after⟩ := NativeGoldNttCompressionRounds.last_step pairs.length
    (fun k => ∃ cell, cell < 2^(pairs.length-k) ∧ fold 4 (pairs.take k) table cell ≠ 0)
    (by simpa [fold] using nonzero) (by
      rintro ⟨cell,inside,diff⟩
      rw [Nat.sub_self,pow_zero,Nat.lt_one_iff] at inside
      rw [inside,List.take_length] at diff
      exact diff missed)
  have inside : index < entries.length := by simpa [pairs] using bound
  let entry := entries[index]
  have found : entries[index]? = some entry := List.getElem?_eq_getElem inside
  have located : pairs[index]? = some entry.2 := by simp [pairs, found]
  obtain ⟨position,actual⟩ := List.getElem?_of_mem (sampled entry (List.mem_of_getElem? found))
  obtain ⟨_,observed,paired⟩ := verified_pair ctx choose memory world work result verified width position entry actual
  refine ⟨index,entry,found,observed,NativeGoldNttCompressionRounds.polynomial_ne_zero _ _ _ ?_,
    NativeGoldNttCompressionRounds.polynomial_degree _ _ _,?_⟩
  · rwa [show pairs.length-index-1+1 = pairs.length-index by omega]
  · apply NativeGoldNttCompressionRounds.polynomial_roots _ _ _ _ _ paired
    intro cell smaller
    rw [← NativeGoldNttCompressionRounds.fold_take_succ 4 pairs index entry.2 located]
    by_contra diff
    exact after ⟨cell,by simpa [Nat.sub_sub] using smaller,diff⟩

/-- If a nonzero table folds to zero under the actual sampled matrices, one
observed stream returned four roots of the interpolant of the prefix table. -/
theorem missed_table_roots {Memory : Type} (ctx : NativeGoldAccumulatorProgram.Context)
    (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : NativeGoldAccumulatorProgram.Prepared) (result : NativeGoldNttRelationOpenings.Result Memory)
    (verified : (run (NativeGoldAccumulatorProgram.program ctx choose memory) world).run.1 = .verification work result)
    (width : work.queries.bound.first.parameters.width.val = 4)
    (table : ℕ → Fin 4 → Goldilocks) :
    let entries := work.queries.compression.entries
    let pairs := entries.map Prod.snd
    let nodes := NativePackedInterpolation.nodes goldilocksModulus (by decide : 2*4 ≤ goldilocksModulus)
    (∃ cell, cell < 2^pairs.length ∧ table cell ≠ 0) → fold 4 pairs table 0 = 0 →
    ∃ index entry, entries[index]? = some entry ∧
      Drawn world entry.1 (run (NativeGoldAccumulatorProgram.program ctx choose memory) world).run.2 ∧
      let poly := polynomial nodes (pairs.length-index-1) (fold 4 (pairs.take index) table)
      poly ≠ 0 ∧ poly.natDegree ≤ 7 ∧ ∀ lane : Fin 4,
        poly.eval ((entry.1.state.values[lane.val]?.getD 0 : ℕ) : Goldilocks) = 0 :=
  selected_table_roots ctx choose memory world work result verified width _ (fun _ h => h) table

end
end FormalProof4FHE.HasteBoots.NativeGoldAccumulatorChallengeLayout
