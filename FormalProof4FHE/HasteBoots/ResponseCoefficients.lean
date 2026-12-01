module

public import FormalProof4FHE.HasteBoots.CodeCorrespondence
public import FormalProof4FHE.HasteBoots.StructuredOpening
public import FormalProof4FHE.HasteBoots.RowLayout

@[expose] public section

/-!
# Recovering response coefficients from semantic encoded words

This is a total information-theoretic inverse. Its use is confined to the
analysis finishing map and common-source extractor. It is not asserted to be
an efficient production decoder. When m is at most the domain length, every
encoded response recovers its exact original coefficients.
-/

open scoped BigOperators

namespace FormalProof4FHE.HasteBoots.ResponseCoefficients

noncomputable section

variable {F Position Row : Type} [Field F] {m b size : ℕ}

/-- A total inverse; only its behavior on coded words is used. -/
def decode (domain : Position → F) (word : Position → Fin b → F) : Fin m → Fin b → F :=
  Function.invFun (BlockEncoder.encode domain) word

theorem decode_encode [Fintype Position] (domain : Position ↪ F)
    (enough : m ≤ Fintype.card Position) (coefficients : Fin m → Fin b → F) :
    decode domain (BlockEncoder.encode domain coefficients) = coefficients :=
  Function.leftInverse_invFun (BlockEncoder.encode_injective domain enough) coefficients

theorem encode_decode [Fintype Position] [NeZero m] [NeZero b]
    (domain : Position ↪ F) (word : Position → Fin b → F)
    (coded : word ∈ BlockCode.code domain m b) :
    BlockEncoder.encode domain (decode (m := m) domain word) = word := by
  obtain ⟨coefficients, equal⟩ := CodeCorrespondence.baseRepresentation domain word coded
  rw [← equal]
  exact Function.apply_invFun_apply

/-- Row aggregation in the coefficient representation. -/
def aggregate [Fintype Row] (weights : Row → F) (messages : Row → Fin m → Fin b → F) :
    Fin m → Fin b → F := ∑ row, weights row • messages row

/-- The native zero-padding operation commutes with row aggregation. -/
theorem padded_aggregate [Fintype Row] (weights : Row → F) (messages : Row → Fin size → F) :
    RowLayout.padded (m := m) (b := b) (fun right => ∑ row, weights row * messages row right) =
      aggregate weights (fun row => RowLayout.padded (messages row)) := by
  classical
  funext block lane
  by_cases present : (finProdFinEquiv (block, lane)).val < size
  · simp [RowLayout.padded, aggregate, Finset.sum_apply]
  · simp [RowLayout.padded, aggregate, Finset.sum_apply]

/-- Semantic encoding commutes with the native row aggregation. -/
theorem encode_aggregate [Fintype Row] (domain : Position → F) (weights : Row → F)
    (messages : Row → Fin m → Fin b → F) :
    BlockEncoder.encode domain (aggregate weights messages) =
      StructuredOpening.combine weights (fun pos row => BlockEncoder.encode domain (messages row) pos) := by
  classical
  ext pos lane
  simp only [BlockEncoder.encode, aggregate, StructuredOpening.combine, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro row _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_assoc _ _ _

/-- A single set of message-length whole columns determines one common
coefficient matrix for all source rows. -/
theorem existsUnique_source_on_columns (domain : Position ↪ F) (known : Finset Position)
    (raw : Position → Row → Fin b → F) (count : known.card = m) :
    ∃! messages : Row → Fin m → Fin b → F,
      ∀ position ∈ known, ∀ row, BlockEncoder.encode domain (messages row) position = raw position row := by
  classical
  have each (row : Row) := BlockEncoder.existsUnique_encode_on_columns domain known
    (fun position => raw position row) count
  let messages (row : Row) := Classical.choose (each row)
  refine ⟨messages, ?_, ?_⟩
  · intro position member row
    exact (Classical.choose_spec (each row)).1 position member
  · intro other agrees
    funext row
    exact (Classical.choose_spec (each row)).2 (other row) (fun position member => agrees position member row)

/-- Every message-length subset of a frozen checkpoint yields a candidate.
The family is determined before any later opening draw. -/
def sourceCandidate (domain : Position ↪ F) (known : Finset Position)
    (raw : Position → Row → Fin b → F) (selected : known.powersetCard m) :
    Row → Fin m → Fin b → F :=
  Classical.choose (existsUnique_source_on_columns domain selected.val raw
    (Finset.mem_powersetCard.mp selected.property).2)

theorem sourceCandidate_fits (domain : Position ↪ F) (known : Finset Position)
    (raw : Position → Row → Fin b → F) (selected : known.powersetCard m) :
    ∀ position ∈ selected.val, ∀ row,
      BlockEncoder.encode domain (sourceCandidate domain known raw selected row) position = raw position row :=
  (Classical.choose_spec (existsUnique_source_on_columns domain selected.val raw
    (Finset.mem_powersetCard.mp selected.property).2)).1

theorem sourceCandidate_index_card (known : Finset Position) :
    Fintype.card ↥(known.powersetCard m) = known.card.choose m := by
  classical
  rw [Fintype.card_coe, Finset.card_powersetCard]

/-- Whole-column disagreements restricted to the recovered checkpoint. -/
def sourceDiscrepancies (domain : Position ↪ F) (known : Finset Position)
    (raw : Position → Row → Fin b → F) (source : Row → Fin m → Fin b → F) : Finset Position :=
  open scoped Classical in
  known.filter (fun pos => ∃ row, BlockEncoder.encode domain (source row) pos ≠ raw pos row)

open scoped Classical in
/-- Enough recovered columns for two discrepancy budgets imply that the
nearby coefficient table is unique. -/
theorem source_eq_of_discrepancies [DecidableEq Position]
    (domain : Position ↪ F) (known : Finset Position) (raw : Position → Row → Fin b → F)
    (left right : Row → Fin m → Fin b → F) (leftBudget rightBudget : ℕ)
    (leftNear : (sourceDiscrepancies domain known raw left).card ≤ leftBudget)
    (rightNear : (sourceDiscrepancies domain known raw right).card ≤ rightBudget)
    (enough : m + leftBudget + rightBudget ≤ known.card) :
    left = right := by
  let bad := sourceDiscrepancies domain known raw left ∪ sourceDiscrepancies domain known raw right
  have badBound : bad.card ≤ leftBudget + rightBudget :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add leftNear rightNear)
  have badSubset : bad ⊆ known := by
    exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have goodCount : m ≤ (known \ bad).card := by
    have partition := Finset.card_sdiff_add_card_eq_card badSubset
    omega
  obtain ⟨selected, included, size⟩ := Finset.exists_subset_card_eq goodCount
  obtain ⟨recovered, _, unique⟩ := existsUnique_source_on_columns domain selected raw size
  have fits (source : Row → Fin m → Fin b → F)
      (inBad : sourceDiscrepancies domain known raw source ⊆ bad) :
      ∀ pos ∈ selected, ∀ row, BlockEncoder.encode domain (source row) pos = raw pos row := by
    intro pos member row
    obtain ⟨present, clean⟩ := Finset.mem_sdiff.mp (included member)
    by_contra differs
    exact clean (inBad (Finset.mem_filter.mpr ⟨present, ⟨row, differs⟩⟩))
  exact (unique left (fits left Finset.subset_union_left)).trans
    (unique right (fits right Finset.subset_union_right)).symm

/-- Choose a nearby table using the immutable checkpoint alone. -/
def nearbySource (domain : Position ↪ F) (known : Finset Position)
    (raw : Position → Row → Fin b → F) (radius : ℕ) : Option (Row → Fin m → Fin b → F) :=
  open scoped Classical in
  if found : ∃ source : Row → Fin m → Fin b → F,
      (sourceDiscrepancies domain known raw source).card ≤ radius then
    some (Classical.choose found)
  else none

open scoped Classical in
theorem nearbySource_eq_some [DecidableEq Position] (domain : Position ↪ F) (known : Finset Position)
    (raw : Position → Row → Fin b → F) (radius : ℕ) (source : Row → Fin m → Fin b → F)
    (near : (sourceDiscrepancies domain known raw source).card ≤ radius)
    (enough : m + radius + radius ≤ known.card) :
    nearbySource domain known raw radius = some source := by
  have found : ∃ other : Row → Fin m → Fin b → F,
      (sourceDiscrepancies domain known raw other).card ≤ radius := ⟨source, near⟩
  unfold nearbySource
  rw [dite_eq_left found]
  exact congrArg some (source_eq_of_discrepancies domain known raw _ _ radius radius
    (Classical.choose_spec found) near enough)

open scoped Classical in
/-- A coefficient table that fits at least the message length of recovered
columns is represented by one of the checkpoint interpolation indices. -/
theorem exists_sourceCandidate_eq_of_discrepancies [DecidableEq Position]
    (domain : Position ↪ F) (known : Finset Position) (raw : Position → Row → Fin b → F)
    (source : Row → Fin m → Fin b → F) (radius : ℕ)
    (near : (sourceDiscrepancies domain known raw source).card ≤ radius)
    (enough : m + radius ≤ known.card) :
    ∃ selected : known.powersetCard m, sourceCandidate domain known raw selected = source := by
  let bad := sourceDiscrepancies domain known raw source
  have inside : bad ⊆ known := Finset.filter_subset _ _
  have goodCount : m ≤ (known \ bad).card := by
    have partition := Finset.card_sdiff_add_card_eq_card inside
    change bad.card ≤ radius at near
    omega
  obtain ⟨subset, covers, size⟩ := Finset.exists_subset_card_eq goodCount
  let selected : known.powersetCard m :=
    ⟨subset, Finset.mem_powersetCard.mpr ⟨fun _ member => (Finset.mem_sdiff.mp (covers member)).1, size⟩⟩
  obtain ⟨recovered, _, unique⟩ := existsUnique_source_on_columns domain subset raw size
  refine ⟨selected, (unique _ (sourceCandidate_fits domain known raw selected)).trans (unique _ ?_).symm⟩
  intro pos member row
  obtain ⟨present, clean⟩ := Finset.mem_sdiff.mp (covers member)
  by_contra differs
  exact clean (Finset.mem_filter.mpr ⟨present, ⟨row, differs⟩⟩)

/-- Every weighted response agreeing on the same message-length set of
columns has exactly the coefficients obtained by aggregating the source. -/
theorem response_eq_aggregate_on_columns [Fintype Row] (domain : Position ↪ F)
    (known : Finset Position) (raw : Position → Row → Fin b → F) (count : known.card = m)
    (messages : Row → Fin m → Fin b → F) (weights : Row → F) (response : Fin m → Fin b → F)
    (sourceFits : ∀ position ∈ known, ∀ row,
      BlockEncoder.encode domain (messages row) position = raw position row)
    (responseFits : ∀ position ∈ known,
      BlockEncoder.encode domain response position = StructuredOpening.combine weights raw position) :
    response = aggregate weights messages := by
  obtain ⟨chosen, _, unique⟩ := BlockEncoder.existsUnique_encode_on_columns domain known
    (StructuredOpening.combine weights raw) count
  have aggregateFits : ∀ position ∈ known,
      BlockEncoder.encode domain (aggregate weights messages) position = StructuredOpening.combine weights raw position := by
    intro position member
    rw [encode_aggregate]
    simp only [StructuredOpening.combine, sourceFits position member]
  exact (unique response responseFits).trans (unique _ aggregateFits).symm

/-- The coefficient inverse is linear on coded rows of one common source. -/
theorem decode_combine [Fintype Position] [Fintype Row] [NeZero m] [NeZero b]
    (domain : Position ↪ F) (enough : m ≤ Fintype.card Position)
    (weights : Row → F) (source : Position → Row → Fin b → F)
    (coded : CommonSource.RowsIn (BlockCode.code domain m b) source) :
    decode (m := m) domain (StructuredOpening.combine weights source) =
      aggregate weights (fun row => decode domain (fun pos => source pos row)) := by
  apply BlockEncoder.encode_injective domain enough
  rw [encode_decode domain _ (StructuredOpening.combine_mem _ weights source coded), encode_aggregate]
  congr 1
  funext pos row
  exact (congrFun (encode_decode domain (fun pos => source pos row) (coded row)) pos).symm

/-- Truncation to the original message length commutes with aggregation, even
when the source coefficients contain nonzero entries in padding positions. -/
theorem recover_aggregate [Fintype Row] (capacity : size ≤ m * b)
    (weights : Row → F) (messages : Row → Fin m → Fin b → F) :
    RowLayout.recover capacity (aggregate weights messages) =
      fun index => ∑ row, weights row * RowLayout.recover capacity (messages row) index := by
  classical
  funext index
  simp only [RowLayout.recover, aggregate, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

end

end FormalProof4FHE.HasteBoots.ResponseCoefficients
