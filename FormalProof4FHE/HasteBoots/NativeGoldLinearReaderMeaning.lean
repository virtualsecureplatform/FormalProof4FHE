module
public import FormalProof4FHE.HasteBoots.NativeGoldLinearReaderLaw
public import FormalProof4FHE.HasteBoots.NativeGoldPackedChallengeMeaning
@[expose] public section

/-! The exact original native draw words determine both the completed
coefficient vector and the semantic raw matrix pair. No replacement matrices,
post-query folds, selected equal entry or private source table is introduced. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldLinearReaderMeaning
open NativeGoldLinearReaders (Reader)
open NativeGoldNttRelationSampling (Compression Draw)
open NativeTranscript (Transcript Observation)
open NativeUsizeMessage (Usize)
open NativeFieldRepresentation (GoldWord goldValue)
open NativeFields (Goldilocks goldilocksModulus)
open InputIndexedOracle (World)
noncomputable section
variable {width : Usize} {fuel : ℕ} {world : World} {base : Transcript}
  {after : Compression} {log : List Observation} {ordinal : ℕ}

private theorem point_list {A : Type} (values : List A) (fallback : A) (n : ℕ) (length : values.length = n) :
    List.ofFn (fun index : Fin n => values[index.val]?.getD fallback) = values := by
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using length.symm
  · intro index inside other
    simp only [List.getElem_ofFn,List.getElem?_eq_getElem other,Option.getD_some]

def words (reader : Reader width fuel world base after log ordinal) : Fin width.val → GoldWord :=
  fun index => reader.entry.1.values[index.val]?.getD 0

theorem words_list (reader : Reader width fuel world base after log ordinal) :
    List.ofFn (words reader) = reader.entry.1.values :=
  point_list _ _ _ (NativeGoldLinearReaderCuts.values_length reader)

theorem words_value (reader : Reader width fuel world base after log ordinal) :
    (fun index => goldValue (words reader index)) =
      (fun index : Fin width.val => (reader.entry.1.state.values[index.val]?.getD 0 : Goldilocks)) := by
  have exactWords := NativePrimeRequest.finished_gold_exact fuel reader.entry.1.request.before .vector
    reader.entry.1.request.label reader.entry.1.request.count world reader.entry.1.state reader.entry.1.after reader.checked.1
  have length : reader.entry.1.state.values.length = width.val := by
    simpa only [reader.requested,NativeGoldLinearSampling.request] using exactWords.1
  funext index
  have inside : index.val < reader.entry.1.state.values.length := by rw [length]; exact index.isLt
  have canonical := (exactWords.2 _ (List.getElem_mem inside)).1
  simp only [words,Draw.values,List.getElem?_map,List.getElem?_eq_getElem inside,Option.map_some,
    Option.getD_some,goldValue,canonical]

theorem pair_value (reader : Reader width fuel world base after log ordinal)
    (small : 2*width.val ≤ goldilocksModulus) :
    NativeGoldPackedMeaning.pairValue width.val reader.entry.2 =
      PackedSumcheckRound.challengePair (NativePackedInterpolation.nodes goldilocksModulus small)
        (fun index => goldValue (words reader index)) := by
  apply NativeGoldPackedChallengeMeaning.semantic width.val (words reader)
    (NativeGoldLinearReaderCuts.geometry reader).1 (NativeGoldLinearReaderCuts.geometry reader).2.1 small
  rw [words_list]
  exact reader.checked.2

theorem values (reader : Reader width fuel world base after log ordinal) :
    NativeFieldVectorLaw.values goldilocksModulus fuel width.val (NativeGoldLinearReaderCuts.phase reader) world =
      some (fun index => goldValue (words reader index)) := by
  rw [words_value]
  exact NativeGoldLinearReaderLaw.values reader

end
end FormalProof4FHE.HasteBoots.NativeGoldLinearReaderMeaning
