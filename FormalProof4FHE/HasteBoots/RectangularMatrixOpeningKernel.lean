module

public import FormalProof4FHE.HasteBoots.RectangularMatrixResponse
public import FormalProof4FHE.HasteBoots.RectangularOpeningKernel
@[expose] public section

/-! Fixed-word matrix opening soundness with independent test, packing and
code-symbol widths, arbitrary probabilistic response state, and one later
shared ordered column vector. One query-independent coefficient table is
extracted from the common decoder. This is an interactive algebraic theorem;
native Fiat–Shamir composition and efficient public extraction remain open. -/
namespace FormalProof4FHE.HasteBoots.RectangularMatrixOpeningKernel
open ProbabilityTheory Matrix OracleComp
noncomputable section
variable {F Position Left Response : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype Position] [DecidableEq Position] [Fintype Left] {m packingWidth codeWidth size : ℕ}

def encodeMessages {lanes : ℕ} (domain : Position → F) (messages : Fin lanes → Fin size → F) :
    Fin lanes → Position → Fin codeWidth → F :=
  fun lane => BlockEncoder.encode domain (RowLayout.padded (m := m) (messages lane))

/-- Depends only on the available word, code, original message length and radius. -/
def extract (domain : Position ↪ F) (capacity : size ≤ m*codeWidth) (radius : ℕ)
    (word : Position → (Left × Fin packingWidth) → Fin codeWidth → F) : Left → Fin size → Fin packingWidth → F :=
  RectangularMatrixResponse.extractTable domain capacity (CommonSource.decode (BlockCode.code domain m codeWidth) radius word)

omit [Fintype F] [DecidableEq Position] in
/-- The common decoder and coefficient inverse recover an honestly encoded
table exactly, without depending on any left/right opening query. -/
theorem extract_encoded [NeZero codeWidth] (domain : Position ↪ F) (enough : m ≤ Fintype.card Position) (capacity : size ≤ m*codeWidth)
    (table : Left → Fin size → Fin packingWidth → F) :
    extract domain capacity 0 (fun pos row => BlockEncoder.encode domain
      (RowLayout.padded (m := m) (b := codeWidth) (fun right => table row.1 right row.2)) pos) = table := by
  classical
  let word := fun pos (row : Left × Fin packingWidth) => BlockEncoder.encode domain
    (RowLayout.padded (m := m) (b := codeWidth) (fun right => table row.1 right row.2)) pos
  have coded : CommonSource.RowsIn (BlockCode.code domain m codeWidth) word :=
    fun row => BlockEncoder.encode_mem_code domain _
  have close := (CommonSource.decode_nearby (BlockCode.code domain m codeWidth) 0 word ⟨word,coded,by simp⟩).2
  have same := (hammingDist_eq_zero.mp (Nat.le_zero.mp close)).symm
  change RectangularMatrixResponse.extractTable domain capacity (CommonSource.decode (BlockCode.code domain m codeWidth) 0 word) = table
  rw [same]
  exact RectangularMatrixResponse.extractTable_encoded domain enough capacity table

def Checks {lanes : ℕ} (domain : Position → F)
    (word : Position → (Left × Fin packingWidth) → Fin codeWidth → F)
    (weights : Fin lanes → (Left × Fin packingWidth) → F) (messages : Fin lanes → Fin size → F)
    {queries : ℕ} (draw : Fin queries → Position) : Prop :=
  ∀ lane, ColumnOpening.Agrees (StructuredOpening.combine (weights lane) word) (encodeMessages (m := m) domain messages lane) draw

omit [Fintype F] [DecidableEq F] [Fintype Position] [DecidableEq Position] in
/-- If the ordered draws cover the fixed interpolation columns, each
checked native message is the encoding of the corresponding source aggregate. -/
theorem checked_messages_on_columns {lanes queries : ℕ} (domain : Position ↪ F)
    (known : Finset Position) (count : known.card = m)
    (word : Position → (Left × Fin packingWidth) → Fin codeWidth → F)
    (source : (Left × Fin packingWidth) → Fin m → Fin codeWidth → F)
    (fits : ∀ position ∈ known, ∀ row, BlockEncoder.encode domain (source row) position = word position row)
    (weights : Fin lanes → (Left × Fin packingWidth) → F) (messages : Fin lanes → Fin size → F)
    (draw : Fin queries → Position) (covers : ∀ position ∈ known, ∃ index, draw index = position)
    (checks : Checks (m := m) domain word weights messages draw) :
    ∀ lane, RowLayout.padded (m := m) (b := codeWidth) (messages lane) =
      ResponseCoefficients.aggregate (weights lane) source := by
  intro lane
  apply ResponseCoefficients.response_eq_aggregate_on_columns domain known word count source (weights lane)
    (RowLayout.padded (messages lane)) fits
  intro position member
  obtain ⟨index, rfl⟩ := covers position member
  exact (checks lane index).symm

omit [Fintype F] [DecidableEq F] [DecidableEq Position] in
/-- Equality of the bound structured response words implies equality of
the native finish and the candidate table's matrix evaluation. -/
theorem finish_eq_of_response_words [NeZero m] [NeZero codeWidth]
    (domain : Position ↪ F) (enough : m ≤ Fintype.card Position) (capacity : size ≤ m * codeWidth)
    (source : (Left × Fin packingWidth) → Fin m → Fin codeWidth → F)
    (left : Left → Matrix (Fin packingWidth) (Fin packingWidth) F)
    (right : Fin size → Matrix (Fin packingWidth) (Fin packingWidth) F)
    (messages : Fin packingWidth → Fin size → F)
    (equal : ∀ lane, encodeMessages (m := m) (codeWidth := codeWidth) domain messages lane =
      StructuredOpening.combine (RectangularMatrixResponse.weights left lane)
        (fun position row => BlockEncoder.encode domain (source row) position)) :
    RectangularMatrixResponse.finishMessage right messages =
      matrixEvaluation left right (RectangularMatrixResponse.extractTable domain capacity
        (fun position row => BlockEncoder.encode domain (source row) position)) := by
  let codedSource := fun position row => BlockEncoder.encode domain (source row) position
  have coded : CommonSource.RowsIn (BlockCode.code domain m codeWidth) codedSource :=
    fun row => BlockEncoder.encode_mem_code domain (source row)
  have encoded : (fun lane => BlockEncoder.encode domain (RowLayout.padded (m := m) (b := codeWidth) (messages lane))) =
      fun lane => StructuredOpening.combine (RectangularMatrixResponse.weights left lane) codedSource :=
    funext equal
  rw [← RectangularMatrixResponse.finishEncoded_padded domain enough capacity right messages,
    encoded, RectangularMatrixResponse.finish_structured_eq_evaluation domain enough capacity left right codedSource coded]

omit [Fintype F] [DecidableEq F] [DecidableEq Position] in
/-- The original structured finish agrees with the table interpolated
before the draw, whenever the accepted draw covers its defining columns. -/
theorem finish_eq_interpolated_on_columns [NeZero m] [NeZero codeWidth] {queries : ℕ}
    (domain : Position ↪ F) (enough : m ≤ Fintype.card Position) (capacity : size ≤ m * codeWidth)
    (known : Finset Position) (count : known.card = m)
    (word : Position → (Left × Fin packingWidth) → Fin codeWidth → F)
    (source : (Left × Fin packingWidth) → Fin m → Fin codeWidth → F)
    (fits : ∀ position ∈ known, ∀ row, BlockEncoder.encode domain (source row) position = word position row)
    (left : Left → Matrix (Fin packingWidth) (Fin packingWidth) F)
    (right : Fin size → Matrix (Fin packingWidth) (Fin packingWidth) F)
    (messages : Fin packingWidth → Fin size → F) (draw : Fin queries → Position)
    (covers : ∀ position ∈ known, ∃ index, draw index = position)
    (checks : Checks (m := m) domain word (RectangularMatrixResponse.weights left) messages draw) :
    RectangularMatrixResponse.finishMessage right messages =
      matrixEvaluation left right (RectangularMatrixResponse.extractTable domain capacity
        (fun position row => BlockEncoder.encode domain (source row) position)) := by
  apply finish_eq_of_response_words domain enough capacity source left right messages
  intro lane
  unfold encodeMessages
  rw [checked_messages_on_columns domain known count word source fits
    (RectangularMatrixResponse.weights left) messages draw covers checks lane,
    ResponseCoefficients.encode_aggregate]

omit [Fintype F] [DecidableEq F] in
/-- When a fixed source fits the known columns, any message-length
intersection with the accepted draw suffices to fix the structured finish. -/
theorem finish_eq_of_enough_known_draws [NeZero m] [NeZero codeWidth] {queries : ℕ}
    (domain : Position ↪ F) (enough : m ≤ Fintype.card Position) (capacity : size ≤ m * codeWidth)
    (known : Finset Position)
    (word : Position → (Left × Fin packingWidth) → Fin codeWidth → F)
    (source : (Left × Fin packingWidth) → Fin m → Fin codeWidth → F)
    (fits : ∀ position ∈ known, ∀ row, BlockEncoder.encode domain (source row) position = word position row)
    (left : Left → Matrix (Fin packingWidth) (Fin packingWidth) F)
    (right : Fin size → Matrix (Fin packingWidth) (Fin packingWidth) F)
    (messages : Fin packingWidth → Fin size → F) (draw : Fin queries → Position)
    (covered : m ≤ (known ∩ Finset.univ.image draw).card)
    (checks : Checks (m := m) domain word (RectangularMatrixResponse.weights left) messages draw) :
    RectangularMatrixResponse.finishMessage right messages =
      matrixEvaluation left right (RectangularMatrixResponse.extractTable domain capacity
        (fun position row => BlockEncoder.encode domain (source row) position)) := by
  obtain ⟨selected, included, count⟩ := Finset.exists_subset_card_eq covered
  have selectedFits (position : Position) (member : position ∈ selected) (row : Left × Fin packingWidth) :
      BlockEncoder.encode domain (source row) position = word position row :=
    fits position (Finset.mem_inter.mp (included member)).1 row
  have covers (position : Position) (member : position ∈ selected) : ∃ index, draw index = position := by
    obtain ⟨index, _, equal⟩ := Finset.mem_image.mp (Finset.mem_inter.mp (included member)).2
    exact ⟨index, equal⟩
  exact finish_eq_interpolated_on_columns domain enough capacity selected count word source
    selectedFits left right messages draw covers checks

omit [Fintype F] [DecidableEq F] in
/-- An accepted opening with enough distinct known columns agrees with
some candidate in the family fixed by the original checkpoint. -/
theorem finish_eq_some_source_candidate [NeZero m] [NeZero codeWidth] {queries : ℕ}
    (domain : Position ↪ F) (enough : m ≤ Fintype.card Position) (capacity : size ≤ m * codeWidth)
    (known : Finset Position) (word : Position → (Left × Fin packingWidth) → Fin codeWidth → F)
    (left : Left → Matrix (Fin packingWidth) (Fin packingWidth) F)
    (right : Fin size → Matrix (Fin packingWidth) (Fin packingWidth) F)
    (messages : Fin packingWidth → Fin size → F) (draw : Fin queries → Position)
    (covered : m ≤ (known ∩ Finset.univ.image draw).card)
    (checks : Checks (m := m) domain word (RectangularMatrixResponse.weights left) messages draw) :
    ∃ selected : known.powersetCard m,
      RectangularMatrixResponse.finishMessage right messages =
        matrixEvaluation left right (RectangularMatrixResponse.extractTable domain capacity
          (fun position row => BlockEncoder.encode domain
            (ResponseCoefficients.sourceCandidate domain known word selected row) position)) := by
  obtain ⟨subset, included, count⟩ := Finset.exists_subset_card_eq covered
  let selected : known.powersetCard m :=
    ⟨subset, Finset.mem_powersetCard.mpr ⟨fun _ member => (Finset.mem_inter.mp (included member)).1, count⟩⟩
  refine ⟨selected, finish_eq_interpolated_on_columns domain enough capacity subset count word
    (ResponseCoefficients.sourceCandidate domain known word selected)
    (ResponseCoefficients.sourceCandidate_fits domain known word selected) left right messages draw ?_ checks⟩
  intro position member
  obtain ⟨index, _, equal⟩ := Finset.mem_image.mp (Finset.mem_inter.mp (included member)).2
  exact ⟨index, equal⟩

omit [Fintype F] [DecidableEq F] [Fintype Position] in
/-- Common checked columns select one checkpoint candidate whose
aggregates realize both openings, even with different response lanes
and different weights in each opening. -/
theorem common_candidate_on_draws {firstLanes secondLanes firstQueries secondQueries : ℕ}
    (domain : Position ↪ F) (known : Finset Position)
    (word : Position → (Left × Fin packingWidth) → Fin codeWidth → F)
    (firstWeights : Fin firstLanes → (Left × Fin packingWidth) → F)
    (secondWeights : Fin secondLanes → (Left × Fin packingWidth) → F)
    (firstMessages : Fin firstLanes → Fin size → F) (secondMessages : Fin secondLanes → Fin size → F)
    (firstDraw : Fin firstQueries → Position) (secondDraw : Fin secondQueries → Position)
    (covered : m ≤ ((known ∩ Finset.univ.image firstDraw) ∩ Finset.univ.image secondDraw).card)
    (firstChecks : Checks (m := m) domain word firstWeights firstMessages firstDraw)
    (secondChecks : Checks (m := m) domain word secondWeights secondMessages secondDraw) :
    ∃ selected : known.powersetCard m,
      (∀ lane, RowLayout.padded (m := m) (b := codeWidth) (firstMessages lane) =
        ResponseCoefficients.aggregate (firstWeights lane)
          (ResponseCoefficients.sourceCandidate domain known word selected)) ∧
      (∀ lane, RowLayout.padded (m := m) (b := codeWidth) (secondMessages lane) =
        ResponseCoefficients.aggregate (secondWeights lane)
          (ResponseCoefficients.sourceCandidate domain known word selected)) := by
  obtain ⟨subset, included, count⟩ := Finset.exists_subset_card_eq covered
  let selected : known.powersetCard m := ⟨subset, Finset.mem_powersetCard.mpr
    ⟨fun _ member => (Finset.mem_inter.mp (Finset.mem_inter.mp (included member)).1).1, count⟩⟩
  have firstCovered (position : Position) (member : position ∈ subset) : ∃ index, firstDraw index = position := by
    obtain ⟨index, _, equal⟩ := Finset.mem_image.mp (Finset.mem_inter.mp (Finset.mem_inter.mp (included member)).1).2
    exact ⟨index, equal⟩
  have secondCovered (position : Position) (member : position ∈ subset) : ∃ index, secondDraw index = position := by
    obtain ⟨index, _, equal⟩ := Finset.mem_image.mp (Finset.mem_inter.mp (included member)).2
    exact ⟨index, equal⟩
  let source := ResponseCoefficients.sourceCandidate domain known word selected
  have fits := ResponseCoefficients.sourceCandidate_fits domain known word selected
  exact ⟨selected,
    checked_messages_on_columns domain subset count word source fits firstWeights firstMessages firstDraw firstCovered firstChecks,
    checked_messages_on_columns domain subset count word source fits secondWeights secondMessages secondDraw secondCovered secondChecks⟩

omit [Fintype F] [DecidableEq F] [Fintype Position] [DecidableEq Position] in
/-- If the checked weights distinguish every known column that disagrees
with an interpolation candidate, acceptance forces every sampled known
column to agree with that candidate. -/
theorem sampled_columns_fit_of_separating_weights {lanes queries : ℕ}
    (domain : Position ↪ F) (known : Finset Position)
    (word : Position → (Left × Fin packingWidth) → Fin codeWidth → F)
    (selected : known.powersetCard m)
    (weights : Fin lanes → (Left × Fin packingWidth) → F)
    (messages : Fin lanes → Fin size → F) (draw : Fin queries → Position)
    (covers : ∀ position ∈ selected.val, ∃ index, draw index = position)
    (checks : Checks (m := m) domain word weights messages draw)
    (separates : ∀ position ∈ known,
      (∃ row, BlockEncoder.encode domain
        (ResponseCoefficients.sourceCandidate domain known word selected row) position ≠ word position row) →
      ∃ lane, StructuredOpening.combine (weights lane)
        (fun pos row => BlockEncoder.encode domain
          (ResponseCoefficients.sourceCandidate domain known word selected row) pos) position ≠
          StructuredOpening.combine (weights lane) word position) :
    ∀ index, draw index ∈ known → ∀ row,
      BlockEncoder.encode domain (ResponseCoefficients.sourceCandidate domain known word selected row)
        (draw index) = word (draw index) row := by
  let source := ResponseCoefficients.sourceCandidate domain known word selected
  have messagesEq := checked_messages_on_columns domain selected.val
    (Finset.mem_powersetCard.mp selected.property).2 word source
    (ResponseCoefficients.sourceCandidate_fits domain known word selected) weights messages draw covers checks
  intro index present row
  by_contra differs
  obtain ⟨lane, different⟩ := separates (draw index) present ⟨row, differs⟩
  apply different
  have checked := checks lane index
  change StructuredOpening.combine (weights lane) word (draw index) =
    BlockEncoder.encode domain (RowLayout.padded (m := m) (b := codeWidth) (messages lane)) (draw index) at checked
  rw [messagesEq lane, ResponseCoefficients.encode_aggregate] at checked
  exact checked.symm

omit [Fintype F] [DecidableEq F] [Fintype Position] [DecidableEq Position] in
/-- Once an interpolation candidate is selected by the first opening,
the second opening can reuse it through any message-length set of
fitting known columns in its own draw. -/
theorem common_candidate_on_fitting_draws {firstLanes secondLanes firstQueries secondQueries : ℕ}
    (domain : Position ↪ F) (known : Finset Position)
    (word : Position → (Left × Fin packingWidth) → Fin codeWidth → F)
    (selected : known.powersetCard m)
    (firstWeights : Fin firstLanes → (Left × Fin packingWidth) → F)
    (secondWeights : Fin secondLanes → (Left × Fin packingWidth) → F)
    (firstMessages : Fin firstLanes → Fin size → F) (secondMessages : Fin secondLanes → Fin size → F)
    (firstDraw : Fin firstQueries → Position) (secondDraw : Fin secondQueries → Position)
    (firstCovered : ∀ position ∈ selected.val, ∃ index, firstDraw index = position)
    (secondFit : Finset Position)
    (secondCount : secondFit.card = m)
    (secondCovered : ∀ position ∈ secondFit, ∃ index, secondDraw index = position)
    (fits : ∀ position ∈ secondFit, ∀ row, BlockEncoder.encode domain
      (ResponseCoefficients.sourceCandidate domain known word selected row) position = word position row)
    (firstChecks : Checks (m := m) domain word firstWeights firstMessages firstDraw)
    (secondChecks : Checks (m := m) domain word secondWeights secondMessages secondDraw) :
    (∀ lane, RowLayout.padded (m := m) (b := codeWidth) (firstMessages lane) =
      ResponseCoefficients.aggregate (firstWeights lane)
        (ResponseCoefficients.sourceCandidate domain known word selected)) ∧
    (∀ lane, RowLayout.padded (m := m) (b := codeWidth) (secondMessages lane) =
      ResponseCoefficients.aggregate (secondWeights lane)
        (ResponseCoefficients.sourceCandidate domain known word selected)) := by
  let source := ResponseCoefficients.sourceCandidate domain known word selected
  exact ⟨checked_messages_on_columns domain selected.val
    (Finset.mem_powersetCard.mp selected.property).2 word source
    (ResponseCoefficients.sourceCandidate_fits domain known word selected)
    firstWeights firstMessages firstDraw firstCovered firstChecks,
    checked_messages_on_columns domain secondFit secondCount word source fits
      secondWeights secondMessages secondDraw secondCovered secondChecks⟩

omit [DecidableEq F] [Fintype Position] [DecidableEq Position] [Fintype Left] in
/-- A scalar coordinate where the two column payloads differ witnesses a
surjective linear test on uniform row weights. -/
theorem one_weight_misses_column {Row : Type} [Fintype Row] [SampleableType F]
    [SampleableType (Row → F)] (raw candidate : Row → Fin codeWidth → F)
    (different : candidate ≠ raw) :
    Pr{let weight ← $ᵗ (Row → F)}[
      (∑ row, weight row • candidate row) = ∑ row, weight row • raw row] ≤
      1 / Fintype.card F := by
  classical
  obtain ⟨pivot, differentRow⟩ : ∃ row, candidate row ≠ raw row := by
    by_contra! equal
    exact different (funext equal)
  obtain ⟨coordinate, differentEntry⟩ : ∃ i, candidate pivot i ≠ raw pivot i := by
    by_contra! equal
    exact differentRow (funext equal)
  let delta (row : Row) := candidate row coordinate - raw row coordinate
  let projection : (Row → F) →+ F :=
    { toFun := fun weight => ∑ row, weight row * delta row
      map_zero' := by simp
      map_add' := by
        intro a b
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib] }
  have surjective : Function.Surjective projection := by
    intro value
    refine ⟨fun row => if row = pivot then value / delta pivot else 0, ?_⟩
    change (∑ row, (if row = pivot then value / delta pivot else 0) * delta row) = value
    rw [Finset.sum_eq_single pivot]
    · simpa using div_mul_cancel₀ value (sub_ne_zero.mpr differentEntry)
    · intro row _ differentRow
      simp [differentRow]
    · simp
  let : Fintype projection.ker := Fintype.ofFinite _
  let : SampleableType projection.ker := SampleableType.ofFintype _
  have uniform := UniformImage.uniform_event projection surjective (fun value => value = 0)
  rw [SampleableType.prEvent_uniformSample_eq_singleton, ← one_div] at uniform
  apply (prEvent_mono _ _ _ (fun weight equal => ?_)).trans uniform.le
  have entry := congrFun equal coordinate
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at entry
  change (∑ row, weight row * delta row) = 0
  simp only [delta, mul_sub, Finset.sum_sub_distrib, entry, sub_self]

omit [DecidableEq F] [DecidableEq Position] [Fintype Left] in
/-- Simultaneous separation for a checkpoint-fixed family of candidates.
The same uniform test matrix can be used for every candidate and column. -/
theorem uniform_weights_miss_some_candidate_column {Row Candidate : Type}
    [Fintype Row] [Fintype Candidate] [SampleableType F] [SampleableType (Row → F)]
    (lanes : ℕ) [SampleableType (Fin lanes → Row → F)]
    (raw : Position → Row → Fin codeWidth → F)
    (candidate : Candidate → Position → Row → Fin codeWidth → F) :
    Pr{let weights ← $ᵗ (Fin lanes → Row → F)}[
      ∃ c position, candidate c position ≠ raw position ∧
        ∀ lane, StructuredOpening.combine (weights lane) (candidate c) position =
          StructuredOpening.combine (weights lane) raw position] ≤
      ((Fintype.card Candidate * Fintype.card Position : ℕ) : ENNReal) *
        (1 / Fintype.card F)^lanes := by
  classical
  let event (index : Candidate × Position) (weights : Fin lanes → Row → F) :=
    candidate index.1 index.2 ≠ raw index.2 ∧
      ∀ lane, StructuredOpening.combine (weights lane) (candidate index.1) index.2 =
        StructuredOpening.combine (weights lane) raw index.2
  have bound (index : Candidate × Position) :
      Pr{let weights ← $ᵗ (Fin lanes → Row → F)}[event index weights] ≤
        (1 / Fintype.card F)^lanes := by
    by_cases different : candidate index.1 index.2 ≠ raw index.2
    · let test (weight : Row → F) := (∑ row, weight row • candidate index.1 index.2 row) =
        ∑ row, weight row • raw index.2 row
      have repetition := ModuleCodeProximity.uniform_repetition lanes test
      exact (prEvent_mono _ (event index) (fun weights => ∀ lane, test (weights lane))
        (fun _ hit => hit.2)).trans (repetition.le.trans (pow_le_pow_left₀ zero_le
          (one_weight_misses_column (raw index.2) (candidate index.1 index.2) different) lanes))
    · exact (prEvent_eq_zero_of_forall_not _ (event index) (fun _ hit => different hit.1)).le.trans zero_le
  have union := prEvent_exists_le_card_mul ($ᵗ (Fin lanes → Row → F) : ProbComp _) event bound
  exact (prEvent_mono _ _ (fun weights => ∃ index, event index weights)
    (fun _ ⟨c, position, hit⟩ => ⟨(c, position), hit⟩)).trans
    (by simpa only [Fintype.card_prod] using union)

theorem soundness_bound [NeZero m] [NeZero codeWidth] (domain : Position ↪ F)
    (enough : m ≤ Fintype.card Position) (capacity : size ≤ m*codeWidth) (radius testWidth queries : ℕ)
    (word : Position → (Left × Fin packingWidth) → Fin codeWidth → F)
    (left : Left → Matrix (Fin packingWidth) (Fin packingWidth) F)
    (right : Fin size → Matrix (Fin packingWidth) (Fin packingWidth) F)
    (respond : (Fin testWidth → (Left × Fin packingWidth) → F) → ProbComp Response)
    (testResponse : (Fin testWidth → (Left × Fin packingWidth) → F) → Response → Fin testWidth → Fin size → F)
    (structuredResponse : (Fin testWidth → (Left × Fin packingWidth) → F) → Response → Fin packingWidth → Fin size → F)
    [SampleableType ((Left × Fin packingWidth) → F)]
    [SampleableType (Fin testWidth → (Left × Fin packingWidth) → F)] [SampleableType (Fin queries → Position)]
    [SampleableType (Submodule.span F (Set.range (RectangularBaseProximity.stack word)))]
    [SampleableType (ModuleCodeProximity.toSpan (F := F) (RectangularBaseProximity.stack word)).toAddMonoidHom.ker]
    (large : radius < Fintype.card F)
    (small : 3*radius < Code.minDist (BlockCode.code domain m codeWidth : Set (Position → Fin codeWidth → F))) :
    Pr{let pair ← RectangularOpeningKernel.experiment (F := F) (Row := Left × Fin packingWidth) (Position := Position) testWidth queries respond}[
      RectangularMatrixResponse.finishMessage right (structuredResponse pair.1.1 pair.1.2) ≠
        matrixEvaluation left right (extract domain capacity radius word) ∧
      Checks (m := m) domain word pair.1.1 (testResponse pair.1.1 pair.1.2) pair.2 ∧
      Checks (m := m) domain word (RectangularMatrixResponse.weights left) (structuredResponse pair.1.1 pair.1.2) pair.2] ≤
      ((Code.minDist (BlockCode.code domain m codeWidth : Set (Position → Fin codeWidth → F)) : ENNReal) / Fintype.card F)^testWidth +
      max (ColumnOpening.missBound Position queries (Code.minDist (BlockCode.code domain m codeWidth : Set (Position → Fin codeWidth → F)) - radius))
        (ColumnOpening.missBound Position queries (radius+1)) := by
  classical
  let source := CommonSource.decode (BlockCode.code domain m codeWidth) radius word
  have sourceC := CommonSource.decode_rowsIn (BlockCode.code domain m codeWidth) radius (BlockCode.code domain m codeWidth).zero_mem word
  let randomClaim := fun matrix response => encodeMessages (m := m) (codeWidth := codeWidth) domain (testResponse matrix response)
  let structuredClaim := fun matrix response => encodeMessages (m := m) (codeWidth := codeWidth) domain (structuredResponse matrix response)
  let finish := RectangularMatrixResponse.finishEncoded domain capacity right
  have bound := RectangularOpeningKernel.soundness_bound domain m radius testWidth queries word
    (RectangularMatrixResponse.weights left) respond randomClaim structuredClaim finish large small
    (fun matrix response lane => BlockEncoder.encode_mem_code domain (RowLayout.padded (m := m) (testResponse matrix response lane)))
    (fun matrix response lane => BlockEncoder.encode_mem_code domain (RowLayout.padded (m := m) (structuredResponse matrix response lane)))
  dsimp only at bound
  let coreEvent := fun pair : ((Fin testWidth → (Left × Fin packingWidth) → F) × Response) × (Fin queries → Position) =>
    finish (structuredClaim pair.1.1 pair.1.2) ≠ finish (fun lane => StructuredOpening.combine (RectangularMatrixResponse.weights left lane) source) ∧
    Checks (m := m) domain word pair.1.1 (testResponse pair.1.1 pair.1.2) pair.2 ∧
    Checks (m := m) domain word (RectangularMatrixResponse.weights left) (structuredResponse pair.1.1 pair.1.2) pair.2
  change Pr{let pair ← RectangularOpeningKernel.experiment (F := F) (Row := Left × Fin packingWidth) (Position := Position) testWidth queries respond}[coreEvent pair] ≤ _ at bound
  let event := fun pair : ((Fin testWidth → (Left × Fin packingWidth) → F) × Response) × (Fin queries → Position) =>
    RectangularMatrixResponse.finishMessage right (structuredResponse pair.1.1 pair.1.2) ≠ matrixEvaluation left right (extract domain capacity radius word) ∧
    Checks (m := m) domain word pair.1.1 (testResponse pair.1.1 pair.1.2) pair.2 ∧
    Checks (m := m) domain word (RectangularMatrixResponse.weights left) (structuredResponse pair.1.1 pair.1.2) pair.2
  change Pr{let pair ← RectangularOpeningKernel.experiment (F := F) (Row := Left × Fin packingWidth) (Position := Position) testWidth queries respond}[event pair] ≤ _
  refine (prEvent_mono _ event coreEvent ?_).trans bound
  intro pair accepted
  refine ⟨?_,accepted.2⟩
  change RectangularMatrixResponse.finishEncoded domain capacity right
    (fun lane => BlockEncoder.encode domain (RowLayout.padded (m := m) (structuredResponse pair.1.1 pair.1.2 lane))) ≠
      RectangularMatrixResponse.finishEncoded domain capacity right (fun lane => StructuredOpening.combine (RectangularMatrixResponse.weights left lane) source)
  rw [RectangularMatrixResponse.finish_structured_eq_evaluation domain enough capacity left right source sourceC,
    RectangularMatrixResponse.finishEncoded_padded domain enough capacity]
  exact accepted.1
end
end FormalProof4FHE.HasteBoots.RectangularMatrixOpeningKernel
