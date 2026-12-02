module

public import Mathlib.Algebra.Order.Chebyshev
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

/-- Below the interpolation threshold, prescribing a different value at one
additional column yields a full alternative for any observed columns. -/
theorem alternative_on_fewer_columns [Fintype Position] [Nonempty Row] [NeZero b]
    (domain : Position ↪ F) (known : Finset Position) (raw : Position → Row → Fin b → F)
    (reference : Row → Fin m → Fin b → F) (few : known.card < m) (room : m ≤ Fintype.card Position) :
    ∃ table, table ≠ reference ∧
      ∀ p ∈ known, ∀ r, BlockEncoder.encode domain (table r) p = raw p r := by
  classical
  have smaller : known.card < (Finset.univ : Finset Position).card := by simpa using few.trans_le room
  obtain ⟨extra, _, fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card smaller
  obtain ⟨basis, sub, _, count⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ (insert extra known))
    (by simpa [Finset.card_insert_of_notMem fresh] using Nat.succ_le_of_lt few)
    (by simpa using room : m ≤ (Finset.univ : Finset Position).card)
  let modified (p : Position) (r : Row) (c : Fin b) :=
    if p = extra then BlockEncoder.encode domain (reference r) p c + 1 else raw p r c
  obtain ⟨table, fits, _⟩ := existsUnique_source_on_columns domain basis modified count
  refine ⟨table, ?_, ?_⟩
  · rintro rfl
    let r : Row := Classical.choice inferInstance
    have h := congrFun (fits extra (sub (Finset.mem_insert_self _ _)) r) (0 : Fin b)
    simp [modified] at h
  · intro p hp r
    have different : p ≠ extra := fun e => fresh (e ▸ hp)
    simpa [modified, different] using fits p (sub (Finset.mem_insert_of_mem hp)) r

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

/-- Distinct locally consistent coefficient tables have disjoint sets of
interpolating subsets. A table agreeing on t columns occupies choose(t,m)
such subsets of the frozen checkpoint. -/
theorem candidate_agreement_packing (domain : Position ↪ F) (known : Finset Position)
    (raw : Position → Row → Fin b → F) (tables : Finset (Row → Fin m → Fin b → F))
    (agrees : (Row → Fin m → Fin b → F) → Finset Position)
    (inside : ∀ t ∈ tables, agrees t ⊆ known)
    (fits : ∀ t ∈ tables, ∀ p ∈ agrees t, ∀ r, BlockEncoder.encode domain (t r) p = raw p r) :
    ∑ t ∈ tables, (agrees t).card.choose m ≤ known.card.choose m := by
  classical
  let subsets := fun t => (agrees t).powersetCard m
  have separate : (tables : Set _).PairwiseDisjoint subsets := by
    intro x hx y hy different
    apply Finset.disjoint_left.mpr
    intro basis left right
    obtain ⟨leftSub, count⟩ := Finset.mem_powersetCard.mp left
    obtain ⟨rightSub, _⟩ := Finset.mem_powersetCard.mp right
    exact different ((existsUnique_source_on_columns domain basis raw count).unique
      (fun p hp r => fits x hx p (leftSub hp) r) (fun p hp r => fits y hy p (rightSub hp) r))
  have included : tables.biUnion subsets ⊆ known.powersetCard m := by
    intro basis member
    obtain ⟨t, ht, witness⟩ := Finset.mem_biUnion.mp member
    obtain ⟨sub, count⟩ := Finset.mem_powersetCard.mp witness
    exact Finset.mem_powersetCard.mpr ⟨sub.trans (inside t ht), count⟩
  simpa only [Finset.card_biUnion separate, subsets, Finset.card_powersetCard] using Finset.card_le_card included

/-- Including the nearby reference accounts for the interpolation subsets
already occupied by its correct columns before counting alternative tables. -/
theorem alternative_candidate_count (domain : Position ↪ F) (known : Finset Position)
    (raw : Position → Row → Fin b → F) (reference : Row → Fin m → Fin b → F)
    (tables : Finset (Row → Fin m → Fin b → F)) (distinct : reference ∉ tables)
    (agrees : (Row → Fin m → Fin b → F) → Finset Position) (threshold : ℕ)
    (large : ∀ t ∈ tables, threshold ≤ (agrees t).card)
    (inside : ∀ t, t = reference ∨ t ∈ tables → agrees t ⊆ known)
    (fits : ∀ t, t = reference ∨ t ∈ tables → ∀ p ∈ agrees t, ∀ r,
      BlockEncoder.encode domain (t r) p = raw p r) :
    tables.card * threshold.choose m + (agrees reference).card.choose m ≤ known.card.choose m := by
  classical
  have packed := candidate_agreement_packing domain known raw (insert reference tables) agrees
    (fun t ht => inside t (Finset.mem_insert.mp ht)) (fun t ht => fits t (Finset.mem_insert.mp ht))
  rw [Finset.sum_insert distinct] at packed
  have lower := Finset.sum_le_sum (s := tables) (fun t ht => Nat.choose_le_choose m (large t ht))
  simp only [Finset.sum_const, nsmul_eq_mul] at lower
  rw [add_comm]
  exact (Nat.add_le_add_left lower _).trans packed

open ProbabilityTheory in
/-- Ordered draws may determine which alternative table is cited. For an
agreement-size band, charge at most the number of distinct interpolants
that can fit that band, after subtracting the reference's subsets. -/
theorem alternative_draw_band_le [Fintype Position] [DecidableEq Position]
    (domain : Position ↪ F) (known : Finset Position) (raw : Position → Row → Fin b → F)
    (reference : Row → Fin m → Fin b → F) (tables : Finset (Row → Fin m → Fin b → F))
    (distinct : reference ∉ tables) (agrees : (Row → Fin m → Fin b → F) → Finset Position)
    (inside : ∀ t, t = reference ∨ t ∈ tables → agrees t ⊆ known)
    (fits : ∀ t, t = reference ∨ t ∈ tables → ∀ p ∈ agrees t, ∀ r,
      BlockEncoder.encode domain (t r) p = raw p r)
    (lower upper queries : ℕ) (enough : m ≤ lower) [SampleableType (Fin queries → Position)] :
    Pr{let draw ← $ᵗ (Fin queries → Position)}[∃ t ∈ tables,
      lower ≤ (agrees t).card ∧ (agrees t).card ≤ upper ∧ ∀ j, draw j ∈ agrees t] ≤
      (((known.card.choose m - (agrees reference).card.choose m) / lower.choose m : ℕ) : ENNReal) *
        ((upper : ENNReal) / Fintype.card Position)^queries := by
  classical
  let band := tables.filter fun t => lower ≤ (agrees t).card ∧ (agrees t).card ≤ upper
  have sub := Finset.filter_subset (fun t => lower ≤ (agrees t).card ∧ (agrees t).card ≤ upper) tables
  have pack := alternative_candidate_count domain known raw reference band (fun h => distinct (sub h))
    agrees lower (fun _ ht => (Finset.mem_filter.mp ht).2.1)
    (fun t ht => inside t (ht.imp_right (fun h => sub h)))
    (fun t ht => fits t (ht.imp_right (fun h => sub h)))
  have size : band.card ≤ (known.card.choose m - (agrees reference).card.choose m) / lower.choose m :=
    (Nat.le_div_iff_mul_le (Nat.choose_pos enough)).mpr (by omega)
  apply (prEvent_mono ($ᵗ (Fin queries → Position) : ProbComp _) _
    (fun draw => ∃ t ∈ band, ∀ j, draw j ∈ agrees t) ?_).trans
  · apply (prEvent_exists_finset_le_card_mul band ($ᵗ (Fin queries → Position) : ProbComp _)
      (fun t draw => ∀ j, draw j ∈ agrees t) (ε := ((upper : ENNReal) / (Fintype.card Position : ENNReal))^queries) ?_).trans
    · exact mul_le_mul' (Nat.cast_le.mpr size) le_rfl
    · intro t ht
      rw [ColumnOpening.probability_all_draws_in]
      exact pow_le_pow_left' (ENNReal.div_le_div_right (Nat.cast_le.mpr (Finset.mem_filter.mp ht).2.2) _) _
  · rintro draw ⟨t, ht, lo, hi, hit⟩
    exact ⟨t, Finset.mem_filter.mpr ⟨ht, lo, hi⟩, hit⟩

open ProbabilityTheory in
/-- Sum over the exact support size. The reference and the alternatives
are fixed before the draw; the successful table may be selected afterward. -/
theorem alternative_draw_sizes_le [Fintype Position] [DecidableEq Position]
    (domain : Position ↪ F) (known : Finset Position) (raw : Position → Row → Fin b → F)
    (reference : Row → Fin m → Fin b → F) (tables : Finset (Row → Fin m → Fin b → F))
    (distinct : reference ∉ tables) (agrees : (Row → Fin m → Fin b → F) → Finset Position)
    (inside : ∀ t, t = reference ∨ t ∈ tables → agrees t ⊆ known)
    (fits : ∀ t, t = reference ∨ t ∈ tables → ∀ p ∈ agrees t, ∀ r,
      BlockEncoder.encode domain (t r) p = raw p r)
    (extra queries : ℕ) [SampleableType (Fin queries → Position)] :
    Pr{let draw ← $ᵗ (Fin queries → Position)}[∃ t ∈ tables,
      m ≤ (agrees t).card ∧ (agrees t).card ≤ m + extra ∧ ∀ j, draw j ∈ agrees t] ≤
      ∑ d ∈ Finset.range (extra + 1),
        (((known.card.choose m - (agrees reference).card.choose m) / (m+d).choose m : ℕ) : ENNReal) *
        (((m+d : ℕ) : ENNReal) / Fintype.card Position)^queries := by
  let band := fun (d : ℕ) (draw : Fin queries → Position) => ∃ t ∈ tables,
    m+d ≤ (agrees t).card ∧ (agrees t).card ≤ m+d ∧ ∀ j, draw j ∈ agrees t
  apply (prEvent_mono ($ᵗ (Fin queries → Position) : ProbComp _) _
    (fun draw => ∃ d ∈ Finset.range (extra+1), band d draw) ?_).trans
  · apply (prEvent_exists_finset_le _ _ band).trans
    exact Finset.sum_le_sum fun d _ => alternative_draw_band_le domain known raw reference tables distinct
      agrees inside fits (m+d) (m+d) queries (by omega)
  · rintro draw ⟨t, ht, lo, hi, hits⟩
    exact ⟨(agrees t).card-m, Finset.mem_range.mpr (by omega), t, ht, by omega, by omega, hits⟩

open ProbabilityTheory in
/-- All support sizes, including restrictions too short for interpolation. -/
theorem alternative_draw_probability_le [Fintype Position] [DecidableEq Position]
    (domain : Position ↪ F) (known : Finset Position) (raw : Position → Row → Fin b → F)
    (reference : Row → Fin m → Fin b → F) (tables : Finset (Row → Fin m → Fin b → F))
    (distinct : reference ∉ tables) (agrees : (Row → Fin m → Fin b → F) → Finset Position)
    (inside : ∀ t, t = reference ∨ t ∈ tables → agrees t ⊆ known)
    (fits : ∀ t, t = reference ∨ t ∈ tables → ∀ p ∈ agrees t, ∀ r,
      BlockEncoder.encode domain (t r) p = raw p r)
    (extra queries : ℕ) [SampleableType (Fin queries → Position)]
    (capacity : m - 1 ≤ Fintype.card Position) (bounded : ∀ t ∈ tables, (agrees t).card ≤ m + extra) :
    Pr{let draw ← $ᵗ (Fin queries → Position)}[∃ t ∈ tables,
      ∀ j, draw j ∈ agrees t] ≤
      ((Fintype.card Position).choose (m-1) : ENNReal) * (((m-1 : ℕ) : ENNReal) / Fintype.card Position)^queries +
      ∑ d ∈ Finset.range (extra + 1),
        (((known.card.choose m - (agrees reference).card.choose m) / (m+d).choose m : ℕ) : ENNReal) *
        (((m+d : ℕ) : ENNReal) / Fintype.card Position)^queries := by
  classical
  let few := fun draw : Fin queries → Position => (Finset.univ.image draw).card ≤ m-1
  let large := fun draw : Fin queries → Position => ∃ t ∈ tables,
    m ≤ (agrees t).card ∧ (agrees t).card ≤ m+extra ∧ ∀ j, draw j ∈ agrees t
  let sample := ($ᵗ (Fin queries → Position) : ProbComp _)
  apply (prEvent_mono sample _ (fun draw => few draw ∨ large draw) ?_).trans
  · apply (prEvent_or_le sample few large).trans
    apply add_le_add _ (alternative_draw_sizes_le domain known raw reference tables distinct agrees inside fits extra queries)
    have fewBound := ColumnOpening.too_few_known_draws_le (Finset.univ : Finset Position) (m-1) queries (by simpa using capacity)
    simpa [sample, few, ColumnOpening.missBound, Nat.sub_sub_self capacity] using fewBound
  · rintro draw ⟨t, ht, hit⟩
    by_cases size : m ≤ (agrees t).card
    · exact Or.inr ⟨t, ht, size, bounded t ht, hit⟩
    · apply Or.inl
      have sub : Finset.univ.image draw ⊆ agrees t := by
        intro p hp
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
        exact hit j
      exact (Finset.card_le_card sub).trans (by omega)

/-- Interpolation forces an alternative table to miss an overlapping set of
m correct columns, even if the alternative is selected after all draws. -/
theorem agreement_card_lt_of_distinct [DecidableEq Position] (domain : Position ↪ F)
    (known left right : Finset Position) (raw : Position → Row → Fin b → F)
    (x y : Row → Fin m → Fin b → F) (different : x ≠ y) (xl : left ⊆ known) (yr : right ⊆ known)
    (fitsX : ∀ p ∈ left, ∀ r, BlockEncoder.encode domain (x r) p = raw p r)
    (fitsY : ∀ p ∈ right, ∀ r, BlockEncoder.encode domain (y r) p = raw p r) :
    left.card + right.card < known.card + m := by
  have overlap : (left ∩ right).card < m := by
    by_contra! large
    obtain ⟨basis, sub, size⟩ := Finset.exists_subset_card_eq large
    apply different
    exact (existsUnique_source_on_columns domain basis raw size).unique
      (fun p hp r => fitsX p (Finset.mem_inter.mp (sub hp)).1 r)
      (fun p hp r => fitsY p (Finset.mem_inter.mp (sub hp)).2 r)
  have total := Finset.card_union_add_card_inter left right
  have room := Finset.card_le_card (Finset.union_subset xl yr)
  omega

/-- The second moment of column incidence bounds the number of tables of a fixed support size. -/
theorem agreement_table_second_moment {T : Type} (extra : ℕ) (tables : Finset T) (sets : T → Finset (Fin 32))
    (half : ∀ t ∈ tables, (sets t).card = 7 + extra)
    (overlap : ∀ x ∈ tables, ∀ y ∈ tables, x ≠ y → ((sets x) ∩ (sets y)).card ≤ 7) :
    (tables.card * (7 + extra)) ^ 2 ≤ 32 * (tables.card * (tables.card * 7 + extra)) := by
  classical
  let hit := fun t (p : Fin 32) => if p ∈ sets t then 1 else (0 : ℕ)
  let degree := fun p => ∑ t ∈ tables, hit t p
  have row (t : T) : ∑ p, hit t p = (sets t).card := by simp [hit]
  have total : ∑ p, degree p = tables.card * (7 + extra) := by
    simp only [degree, Finset.sum_comm (s := Finset.univ) (t := tables), row]
    simp [Finset.sum_congr rfl half]
  have pair (x y : T) : ∑ p, hit x p * hit y p = ((sets x) ∩ (sets y)).card := by
    have point (p : Fin 32) : hit x p * hit y p = if p ∈ sets x ∩ sets y then 1 else 0 := by
      by_cases hx : p ∈ sets x <;> by_cases hy : p ∈ sets y <;> simp [hit, hx, hy]
    simp only [point]
    generalize sets x ∩ sets y = common
    simp
  have bound (x : T) (hx : x ∈ tables) :
      ∑ y ∈ tables, ((sets x) ∩ (sets y)).card ≤ tables.card * 7 + extra := by
    calc
      _ ≤ ∑ y ∈ tables, (7 + if y = x then extra else 0) := by
        apply Finset.sum_le_sum
        intro y hy
        by_cases eq : y = x
        · simp [eq, half x hx]
        · simpa [eq] using overlap x hx y hy (Ne.symm eq)
      _ = _ := by simp [Finset.sum_add_distrib, hx]
  have second : ∑ p, degree p ^ 2 ≤ tables.card * (tables.card * 7 + extra) := by
    calc
      _ = ∑ x ∈ tables, ∑ y ∈ tables, ∑ p, hit x p * hit y p := by
        simp only [degree, sq, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_comm]
        simp only [Nat.mul_comm]
      _ ≤ ∑ _x ∈ tables, (tables.card * 7 + extra) := by
        simp only [pair]
        exact Finset.sum_le_sum bound
      _ = _ := by simp
  have cs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 32))) (f := degree)
  rw [total] at cs
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_id] at cs
  exact cs.trans (Nat.mul_le_mul_left 32 second)

/-- At most nine dimension-eight tables can each agree on exactly half of the 32 columns. -/
theorem half_agreement_table_count {T : Type} (tables : Finset T) (sets : T → Finset (Fin 32))
    (half : ∀ t ∈ tables, (sets t).card = 16)
    (overlap : ∀ x ∈ tables, ∀ y ∈ tables, x ≠ y → ((sets x) ∩ (sets y)).card ≤ 7) :
    tables.card ≤ 9 := by
  have algebra := agreement_table_second_moment 9 tables sets half overlap
  by_contra! large
  have pos : 0 < tables.card := by omega
  nlinarith [Nat.mul_pos pos (show 0 < tables.card - 9 by omega), Nat.sub_add_cancel (show 9 ≤ tables.card by omega)]

/-- For any fixed word, at most nine distinct tables fit exactly sixteen columns. -/
theorem sixteen_column_table_count (domain : Fin 32 ↪ F) (raw : Fin 32 → Row → Fin b → F)
    (tables : Finset (Row → Fin 8 → Fin b → F)) (sets : (Row → Fin 8 → Fin b → F) → Finset (Fin 32))
    (half : ∀ t ∈ tables, (sets t).card = 16)
    (fits : ∀ t ∈ tables, ∀ p ∈ sets t, ∀ r, BlockEncoder.encode domain (t r) p = raw p r) :
    tables.card ≤ 9 := by
  apply half_agreement_table_count tables sets half
  intro x hx y hy different
  by_contra! large
  obtain ⟨basis, sub, size⟩ := Finset.exists_subset_card_eq (show 8 ≤ (sets x ∩ sets y).card by omega)
  exact different ((existsUnique_source_on_columns domain basis raw size).unique
    (fun p hp => fits x hx p (Finset.mem_inter.mp (sub hp)).1)
    (fun p hp => fits y hy p (Finset.mem_inter.mp (sub hp)).2))

/-- For any fixed word, at most four distinct tables fit exactly seventeen columns. -/
theorem seventeen_column_table_count (domain : Fin 32 ↪ F) (raw : Fin 32 → Row → Fin b → F)
    (tables : Finset (Row → Fin 8 → Fin b → F)) (sets : (Row → Fin 8 → Fin b → F) → Finset (Fin 32))
    (half : ∀ t ∈ tables, (sets t).card = 17)
    (fits : ∀ t ∈ tables, ∀ p ∈ sets t, ∀ r, BlockEncoder.encode domain (t r) p = raw p r) :
    tables.card ≤ 4 := by
  suffices bound : (tables.card * 17)^2 ≤ 32 * (tables.card * (tables.card * 7 + 10)) by
    by_contra! large
    have h := Nat.mul_le_mul_left tables.card (show 5 ≤ tables.card by omega)
    nlinarith
  apply agreement_table_second_moment 10 tables sets half
  intro x hx y hy different
  by_contra! large
  obtain ⟨basis, sub, size⟩ := Finset.exists_subset_card_eq (show 8 ≤ (sets x ∩ sets y).card by omega)
  exact different ((existsUnique_source_on_columns domain basis raw size).unique
    (fun p hp => fits x hx p (Finset.mem_inter.mp (sub hp)).1)
    (fun p hp => fits y hy p (Finset.mem_inter.mp (sub hp)).2))

/-- With 24 reference agreements on 32 columns, a distinct dimension-eight
table fitting 15 columns must fit all eight reference errors. Those eight
columns uniquely determine the table. -/
theorem unique_final_helper_peak
    (domain : Fin 32 ↪ F) (raw : Fin 32 → Row → Fin b → F)
    (reference : Row → Fin 8 → Fin b → F) (agrees : (Row → Fin 8 → Fin b → F) → Finset (Fin 32))
    (fits : ∀ t p, p ∈ agrees t → ∀ r, BlockEncoder.encode domain (t r) p = raw p r) :
    24 ≤ (agrees reference).card →
    ∀ x y, x ≠ reference → y ≠ reference → 15 ≤ (agrees x).card → 15 ≤ (agrees y).card → x = y := by
  classical
  intro close x y dx dy hx hy
  let errors := Finset.univ \ agrees reference
  have bound : errors.card ≤ 8 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have covers (t : Row → Fin 8 → Fin b → F) (different : t ≠ reference) (large : 15 ≤ (agrees t).card) :
      errors ⊆ agrees t ∧ 8 ≤ errors.card := by
    have shared : ((agrees t) ∩ (agrees reference)).card < 8 := by
      by_contra! many
      obtain ⟨basis, sub, size⟩ := Finset.exists_subset_card_eq many
      apply different
      exact (existsUnique_source_on_columns domain basis raw size).unique
        (fun p hp => fits t p (Finset.mem_inter.mp (sub hp)).1)
        (fun p hp => fits reference p (Finset.mem_inter.mp (sub hp)).2)
    have split := Finset.card_sdiff_add_card_inter (agrees t) (agrees reference)
    have inside : agrees t \ agrees reference ⊆ errors := Finset.sdiff_subset_sdiff_left _ (Finset.subset_univ _)
    have full := Finset.eq_of_subset_of_card_le inside (by omega)
    rw [full] at split
    exact ⟨fun p hp => (Finset.mem_sdiff.mp (full.symm ▸ hp : p ∈ agrees t \ agrees reference)).1, by omega⟩
  obtain ⟨xc, size⟩ := covers x dx hx
  have yc := (covers y dy hy).1
  exact (existsUnique_source_on_columns domain errors raw (by omega : errors.card = 8)).unique
    (fun p hp => fits x p (xc hp)) (fun p hp => fits y p (yc hp))

open ProbabilityTheory in
open scoped Classical in
/-- A lower bound on the reference agreement is enough to bound the whole
event over all alternative tables; no separate cap on alternatives is needed. -/
theorem any_alternative_draw_probability_le [Fintype F] [Fintype Row] [Fintype Position] [DecidableEq Position]
    (domain : Position ↪ F) (raw : Position → Row → Fin b → F) (reference : Row → Fin m → Fin b → F)
    (known : Finset Position) (a extra queries : ℕ) [SampleableType (Fin queries → Position)]
    (capacity : m-1 ≤ Fintype.card Position) (room : known.card ≤ a + extra + 1)
    (referenceFits : a ≤ (known.filter (fun p => ∀ r, BlockEncoder.encode domain (reference r) p = raw p r)).card) :
    Pr{let draw ← $ᵗ (Fin queries → Position)}[∃ t : Row → Fin m → Fin b → F, t ≠ reference ∧
      ∀ j, draw j ∈ known ∧ ∀ r, BlockEncoder.encode domain (t r) (draw j) = raw (draw j) r] ≤
      ((Fintype.card Position).choose (m-1) : ENNReal) * (((m-1 : ℕ) : ENNReal) / Fintype.card Position)^queries +
      ∑ d ∈ Finset.range (extra+1),
        (((known.card.choose m - a.choose m) / (m+d).choose m : ℕ) : ENNReal) *
          (((m+d : ℕ) : ENNReal) / Fintype.card Position)^queries := by
  classical
  let agrees := fun (t : Row → Fin m → Fin b → F) => known.filter fun p => ∀ r, BlockEncoder.encode domain (t r) p = raw p r
  let tables := Finset.univ.erase reference
  have sub t : agrees t ⊆ known := Finset.filter_subset _ _
  have fits t p (hp : p ∈ agrees t) := (Finset.mem_filter.mp hp).2
  have enough : a ≤ (agrees reference).card := referenceFits
  have bound t (ht : t ∈ tables) : (agrees t).card ≤ m + extra := by
    have both := agreement_card_lt_of_distinct domain known (agrees t) (agrees reference) raw t reference
      (Finset.mem_erase.mp ht).1 (sub _) (sub _) (fits _) (fits _)
    omega
  refine (prEvent_mono ($ᵗ (Fin queries → Position) : ProbComp _) _ _ ?_).trans
    ((alternative_draw_probability_le domain known raw reference tables (Finset.notMem_erase _ _) agrees
      (fun t _ => sub t) (fun t _ => fits t) extra queries capacity bound).trans ?_)
  · rintro draw ⟨t, distinct, hit⟩
    exact ⟨t, Finset.mem_erase.mpr ⟨distinct, Finset.mem_univ _⟩, fun j => Finset.mem_filter.mpr (hit j)⟩
  · apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro d _
    exact mul_le_mul' (Nat.cast_le.mpr (Nat.div_le_div_right (Nat.sub_le_sub_left (Nat.choose_le_choose m enough) _))) le_rfl

/-- Convert the integer count of ordered draws to a probability with one
common denominator. All binomial quotients in the count use natural division. -/
theorem alternative_count_probability_le (n m a extra queries bits : ℕ) (positive : 0 < n)
    (count : (n.choose (m-1) * (m-1)^queries + ∑ d ∈ Finset.range (extra+1),
        ((n.choose m - a.choose m) / (m+d).choose m) * (m+d)^queries) * 2^bits ≤ n^queries) :
    (n.choose (m-1) : ENNReal) * (((m-1 : ℕ) : ENNReal) / n)^queries +
      ∑ d ∈ Finset.range (extra+1), (((n.choose m - a.choose m) / (m+d).choose m : ℕ) : ENNReal) *
        (((m+d : ℕ) : ENNReal) / n)^queries ≤ 1 / (2 : ENNReal)^bits := by
  have nz : (n : NNReal) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
  have numeric :
      (n.choose (m-1) : NNReal) * (((m-1 : ℕ) : NNReal) / n)^queries +
        ∑ d ∈ Finset.range (extra+1), (((n.choose m - a.choose m) / (m+d).choose m : ℕ) : NNReal) *
          (((m+d : ℕ) : NNReal) / n)^queries ≤ 1 / (2 : NNReal)^bits := by
    simp only [div_pow, ← mul_div_assoc, ← Finset.sum_div, ← add_div]
    rw [div_le_div_iff₀ (pow_pos (Nat.cast_pos.mpr positive) _) (by positivity), one_mul]
    exact_mod_cast count
  simpa only [ENNReal.coe_add, ENNReal.ofNNReal_finsetSum, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_div nz,
    ENNReal.coe_div (by positivity : (2 : NNReal)^bits ≠ 0), ENNReal.coe_natCast, ENNReal.coe_one,
    ENNReal.coe_ofNat] using ENNReal.coe_le_coe.mpr numeric

/-- A locally coded restriction on at least m columns has a unique whole-domain
coefficient table, even if the matching set was chosen after the response. -/
theorem locally_coded_iff_unique_extension {P : Type} [Fintype P] [NeZero m] [NeZero b]
    (domain : Position ↪ F) (positions : P ↪ Position) (raw : Position → Row → Fin b → F)
    (enough : m ≤ Fintype.card P) :
    CommonSource.RowsIn (BlockCode.code (positions.trans domain) m b) (fun p => raw (positions p)) ↔
      ∃! t : Row → Fin m → Fin b → F, ∀ p r, BlockEncoder.encode domain (t r) (positions p) = raw (positions p) r := by
  let restricted := positions.trans domain
  constructor
  · intro coded
    let t := fun r => decode (m := m) restricted (fun p => raw (positions p) r)
    have eqn r : BlockEncoder.encode restricted (t r) = fun p => raw (positions p) r :=
      encode_decode restricted _ (coded r)
    refine ⟨t, fun p r => congrFun (eqn r) p, ?_⟩
    intro other fits
    funext r
    apply BlockEncoder.encode_injective restricted enough
    funext p
    exact (fits p r).trans (congrFun (eqn r) p).symm
  · rintro ⟨t, fits, _⟩ r
    have eqn : BlockEncoder.encode restricted (t r) = fun p => raw (positions p) r := funext (fun p => fits p r)
    exact eqn ▸ BlockEncoder.encode_mem_code restricted (t r)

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
