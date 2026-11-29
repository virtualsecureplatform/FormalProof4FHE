module
public import FormalProof4FHE.HasteBoots.NativeIndexQuoteView
public import FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns
@[expose] public section

/-! At the first read of a descendant column key, the earlier draw is
already fixed by the raw index frame carried in that key. -/
namespace FormalProof4FHE.HasteBoots.NativeFinalColumnOverlap
open InputIndexedOracle (Input World law)
open NativeTranscript (Transcript Execution)
open NativeUsizeMessage (Usize)
open OracleProgram (run)
open OracleSpec OracleComp MeasureTheory ProbabilityTheory
noncomputable section

abbrev domain : Usize := ⟨32, by decide⟩
abbrev count : Usize := ⟨128, by decide⟩
abbrev Draw := Fin 128 → Fin 32

def fewShared (earlier : Input) (parent : Transcript) (label : Input) (world : World) : Prop :=
  let key := NativePrequeryIndexLaw.requestInput parent label domain count
  (NativeIndexQuoteView.draw 5 128 earlier key).elim False (fun first =>
    (NativeIndexFirstReadLaw.values 5 parent label domain count world).elim False (fun second =>
      (Finset.univ.image first ∩ Finset.univ.image second).card < 8))

/-- Conditional on the selected descendant key, the bound uses the
cardinality of the earlier support encoded verbatim in that key. -/
theorem conditional {S A : Type} {past : World → Execution (S ⊕ A)}
    (replay : ObservationReplay.Replayable past) (step : S → OracleMachine.Command S A) (world : World)
    (earlier : Input) (parent : Transcript) (label : Input)
    (selected : CausalStreamExposure.firstRead step (past world).run =
      some (NativePrequeryIndexLaw.requestInput parent label domain count))
    (first : Draw)
    (quoted : NativeIndexQuoteView.draw 5 128 earlier (NativePrequeryIndexLaw.requestInput parent label domain count) = some first)
    (enough : 7 ≤ (Finset.univ.image first).card) :
    (law[|{other | (past other).run = (past world).run}]) {other | fewShared earlier parent label other} ≤
      (((Finset.univ.image first).card.choose 7 : ℕ) : ENNReal) *
        ColumnOpening.missBound (Fin 32) 128 ((Finset.univ.image first).card - 7) := by
  simp only [fewShared, quoted, Option.elim_some]
  rw [NativeIndexFirstReadLaw.conditional_uniform step replay world 5 parent label domain count
    (by decide +kernel) rfl selected]
  change Pr{let second ← $ᵗ Draw}[(Finset.univ.image first ∩ Finset.univ.image second).card < 8] ≤ _
  simp only [Nat.lt_succ_iff]
  exact ColumnOpening.too_few_known_draws_le (Finset.univ.image first) 7 128 enough

/-- A descendant key quoting at least twenty-five earlier distinct
columns has the sharper conditional coverage bound. -/
theorem conditional_large_support {S A : Type} {past : World → Execution (S ⊕ A)}
    (replay : ObservationReplay.Replayable past) (step : S → OracleMachine.Command S A) (world : World)
    (earlier : Input) (parent : Transcript) (label : Input)
    (selected : CausalStreamExposure.firstRead step (past world).run =
      some (NativePrequeryIndexLaw.requestInput parent label domain count))
    (first : Draw)
    (quoted : NativeIndexQuoteView.draw 5 128 earlier (NativePrequeryIndexLaw.requestInput parent label domain count) = some first)
    (enough : 25 ≤ (Finset.univ.image first).card) :
    (law[|{other | (past other).run = (past world).run}]) {other | fewShared earlier parent label other} ≤
      (1 : ENNReal) / 2^133 := by
  simp only [fewShared, quoted, Option.elim_some]
  rw [NativeIndexFirstReadLaw.conditional_uniform step replay world 5 parent label domain count
    (by decide +kernel) rfl selected]
  exact BalancedTwoOpeningColumns.final_known_coverage (Finset.univ.image first) enough

/-- A completed original ancestor fixes the conditional earlier support
even for a later key read before the official ancestor computation. -/
theorem original_quoted {S A : Type} {past : World → Execution (S ⊕ A)}
    (replay : ObservationReplay.Replayable past) (step : S → OracleMachine.Command S A) (world : World)
    (ancestor parent : Transcript) (ancestorLabel label : Input) (firstResult : NativeIndexRequest.Result)
    (executed : (run (NativeIndexRequest.request ancestor ancestorLabel domain count) world).run.1 = some firstResult)
    (labelFits : ancestorLabel.length < TranscriptFrame.lengthLimit) (laterFits : label.length < TranscriptFrame.lengthLimit)
    (framed : NativeTranscriptFraming.Framed ancestor)
    (descendant : NativeTranscriptExtension.Extends firstResult.transcript parent)
    (selected : CausalStreamExposure.firstRead step (past world).run =
      some (NativePrequeryIndexLaw.requestInput parent label domain count))
    (first : Draw) (typed : NativeGoldPcsDraws.typed 5 128 firstResult.draws = some first)
    (enough : 19 ≤ (Finset.univ.image first).card) :
    (law[|{other | (past other).run = (past world).run}])
      {other | fewShared (NativePrequeryIndexLaw.requestInput ancestor ancestorLabel domain count) parent label other} ≤
        (1 : ENNReal) / 2^71 := by
  let target := NativeTranscript.absorb (NativeIndexRequest.prepare parent domain) 2 label
    (TranscriptFrame.littleEndian 8 (count.val * 8))
  have extended := descendant.trans ((NativePrimeIndexExtension.index_prepare parent domain).trans
    (NativeTranscriptExtension.absorb (NativeIndexRequest.prepare parent domain) 2 label
      (TranscriptFrame.littleEndian 8 (count.val * 8))
      ⟨laterFits, by rw [TranscriptFrame.littleEndian_length]; decide +kernel⟩))
  have quoted := NativeIndexQuoteView.draw_quote ancestor target ancestorLabel domain count world firstResult 5
    executed rfl labelFits framed extended
  change NativeIndexQuoteView.draw 5 128 (NativePrequeryIndexLaw.requestInput ancestor ancestorLabel domain count)
    (NativePrequeryIndexLaw.requestInput parent label domain count) = _ at quoted
  rw [typed] at quoted
  simp only [fewShared, quoted, Option.elim_some]
  rw [NativeIndexFirstReadLaw.conditional_uniform step replay world 5 parent label domain count
    (by decide +kernel) rfl selected]
  exact BalancedTwoOpeningColumns.final_second_draw_above_cutoff first enough

end
end FormalProof4FHE.HasteBoots.NativeFinalColumnOverlap
