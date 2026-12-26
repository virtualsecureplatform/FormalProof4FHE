module
public import VCVio.EvalDist.ProbabilityBounds
public import FormalProof4FHE.HasteBoots.AdaptiveTwoOpeningColumns
public import FormalProof4FHE.HasteBoots.MatrixOpeningCompleteness
public import FormalProof4FHE.HasteBoots.NativeFields
public import FormalProof4FHE.HasteBoots.RectangularMatrixOpeningKernel
@[expose] public section

set_option linter.concreteInstances false

/-! A two-opening budget uses code distance jointly, without a decoder radius.
These finite uniform-column bounds still require a native freshness and
response-consistency bridge before they apply to the actual verifier. -/
namespace FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns
open ProbabilityTheory
noncomputable section

def miss (length queries delta : ℕ) : NNReal :=
  (((length-delta : ℕ) : NNReal)/(length : NNReal))^queries

def balanced (length distance queries : ℕ) : NNReal :=
  (((2*length-distance : ℕ) : NNReal)/((2*length : ℕ) : NNReal))^(2*queries)

private theorem base (length distance delta : ℕ) (positive : 0 < length)
    (codeBound : distance ≤ length) (wordBound : delta ≤ length) :
    (((length-delta : ℕ) : NNReal)/(length : NNReal)) *
      (((length-(distance-delta) : ℕ) : NNReal)/(length : NNReal)) ≤
        (((2*length-distance : ℕ) : NNReal)/((2*length : ℕ) : NNReal))^2 := by
  have summed : (length-delta)+(length-(distance-delta)) ≤ 2*length-distance := by omega
  let x : ℝ := ((length-delta : ℕ) : ℝ)
  let y : ℝ := ((length-(distance-delta) : ℕ) : ℝ)
  let z : ℝ := ((2*length-distance : ℕ) : ℝ)
  have realSum : x+y ≤ z := by
    dsimp [x,y,z]
    exact_mod_cast summed
  have positiveLength : (0 : ℝ) < length := by exact_mod_cast positive
  have square : 4*x*y ≤ z^2 := by
    have difference : 0 ≤ (z-(x+y))*(z+(x+y)) :=
      mul_nonneg (sub_nonneg.mpr realSum) (by dsimp [x,y,z]; positivity)
    nlinarith [sq_nonneg (x-y)]
  rw [← NNReal.coe_le_coe]
  change (x/(length : ℝ))*(y/(length : ℝ)) ≤ (z/((2*length : ℕ) : ℝ))^2
  rw [Nat.cast_mul,Nat.cast_ofNat,div_mul_div_comm,div_pow]
  apply (div_le_div_iff₀ (mul_pos positiveLength positiveLength)
    (pow_pos (mul_pos (by norm_num) positiveLength) 2)).mpr
  nlinarith [mul_le_mul_of_nonneg_right square (sq_nonneg (length : ℝ))]

theorem pair_nnreal (length distance delta queries : ℕ) (positive : 0 < length)
    (codeBound : distance ≤ length) (wordBound : delta ≤ length) :
    miss length queries delta * miss length queries (distance-delta) ≤ balanced length distance queries := by
  unfold miss balanced
  rw [← mul_pow,pow_mul]
  exact pow_le_pow_left₀ zero_le (base length distance delta positive codeBound wordBound) queries

theorem coe_miss (length queries delta : ℕ) (positive : 0 < length) :
    ((miss length queries delta : NNReal) : ENNReal) =
      (((length-delta : ℕ) : ENNReal)/(length : ENNReal))^queries := by
  simp only [miss,ENNReal.coe_pow,
    ENNReal.coe_div (Nat.cast_ne_zero.mpr (Nat.ne_of_gt positive)),ENNReal.coe_natCast]

theorem pair_ennreal (length distance delta queries : ℕ) (positive : 0 < length)
    (codeBound : distance ≤ length) (wordBound : delta ≤ length) :
    (((length-delta : ℕ) : ENNReal)/(length : ENNReal))^queries *
      (((length-(distance-delta) : ℕ) : ENNReal)/(length : ENNReal))^queries ≤
        (balanced length distance queries : ENNReal) := by
  have cast := ENNReal.coe_le_coe.mpr (pair_nnreal length distance delta queries positive codeBound wordBound)
  rw [ENNReal.coe_mul,coe_miss length queries delta positive,coe_miss length queries (distance-delta) positive] at cast
  exact cast

theorem adaptive_bound {Position Symbol : Type} [Fintype Position] [Nonempty Position]
    [DecidableEq Position] [DecidableEq Symbol] (C : Set (Position → Symbol)) (raw first : Position → Symbol)
    (codedFirst : first ∈ C) (queries : ℕ) [SampleableType (Fin queries → Position)]
    (respond : (Fin queries → Position) → ProbComp (Position → Symbol)) :
    Pr{let accepted ← AdaptiveTwoOpeningColumns.experiment C raw first queries queries respond}[accepted] ≤
      (balanced (Fintype.card Position) (Code.minDist C) queries : ENNReal) := by
  have codeBound := Code.dist_le_card C
  rw [Code.dist_eq_minDist] at codeBound
  exact (AdaptiveTwoOpeningColumns.product_bound C raw first codedFirst queries queries respond).trans
    (pair_ennreal _ _ _ queries Fintype.card_pos codeBound hammingDist_le_card_fintype)

/-- Four independent Goldilocks rows suffice to separate the entire
final-source checkpoint family across all 32 columns. -/
theorem final_candidate_weight_rate :
    ((Nat.choose 32 8 * 32 : ℕ) : NNReal) *
      (1 / (Fintype.card NativeFields.Goldilocks : NNReal))^4 ≤ (1 : NNReal) / 2^227 := by
  rw [← NNReal.coe_le_coe]
  norm_num [NativeFields.goldilocks_card, NativeFields.goldilocksModulus,
    show Nat.choose 32 8 = 10518300 by decide]

/-- For a checkpoint-fixed final source, four independent uniform test rows
simultaneously distinguish the discrepant columns of every candidate. -/
theorem final_candidate_weight_bound {Row : Type} [Fintype Row]
    [SampleableType NativeFields.Goldilocks] [SampleableType (Row → NativeFields.Goldilocks)]
    [SampleableType (Fin 4 → Row → NativeFields.Goldilocks)]
    (domain : Fin 32 ↪ NativeFields.Goldilocks) (known : Finset (Fin 32))
    (raw : Fin 32 → Row → Fin 4 → NativeFields.Goldilocks) :
    let candidate (selected : known.powersetCard 8) (pos : Fin 32) (row : Row) :=
      BlockEncoder.encode domain (ResponseCoefficients.sourceCandidate domain known raw selected row) pos
    Pr{let weights ← $ᵗ (Fin 4 → Row → NativeFields.Goldilocks)}[
      ∃ selected position, candidate selected position ≠ raw position ∧
        ∀ lane, StructuredOpening.combine (weights lane) (candidate selected) position =
          StructuredOpening.combine (weights lane) raw position] ≤
      (1 : ENNReal) / 2^227 := by
  intro candidate
  have bound := RectangularMatrixOpeningKernel.uniform_weights_miss_some_candidate_column 4 raw candidate
  have available : known.card ≤ 32 := by simpa using Finset.card_le_univ known
  rw [ResponseCoefficients.sourceCandidate_index_card, Fintype.card_fin] at bound
  have count : ((known.card.choose 8 * 32 : ℕ) : ENNReal) ≤
      ((Nat.choose 32 8 * 32 : ℕ) : ENNReal) := by
    exact Nat.cast_le.mpr (Nat.mul_le_mul_right 32 (Nat.choose_le_choose 8 available))
  have rate := ENNReal.coe_le_coe.mpr final_candidate_weight_rate
  push_cast [ENNReal.coe_div] at rate
  exact bound.trans ((mul_le_mul' count le_rfl).trans (by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using rate))

open scoped Classical in
/-- If every interpolated full table fits at most `cap` columns, separated
test weights impose the same cap on any response fixed before the index draw. -/
theorem final_test_bound_of_candidate_cap {Row : Type} [Fintype Row]
    (domain : Fin 32 ↪ NativeFields.Goldilocks)
    (word : Fin 32 → Row → Fin 4 → NativeFields.Goldilocks)
    (weights : Fin 4 → Row → NativeFields.Goldilocks)
    (response : Fin 4 → Fin 8 → Fin 4 → NativeFields.Goldilocks)
    (cap : ℕ) (minimum : 7 ≤ cap)
    (limited : ∀ table : Row → Fin 8 → Fin 4 → NativeFields.Goldilocks,
      (Finset.univ.filter (fun j => ∀ r, BlockEncoder.encode domain (table r) j = word j r)).card ≤ cap)
    (separated : ∀ (selected : (Finset.univ : Finset (Fin 32)).powersetCard 8) j,
      let table := ResponseCoefficients.sourceCandidate domain Finset.univ word selected
      (∀ lane, StructuredOpening.combine (weights lane) (fun p r => BlockEncoder.encode domain (table r) p) j =
        StructuredOpening.combine (weights lane) word j) →
      ∀ r, BlockEncoder.encode domain (table r) j = word j r)
    [SampleableType (Fin 128 → Fin 32)] :
    Pr{let draw ← $ᵗ (Fin 128 → Fin 32)}[∀ i lane,
      BlockEncoder.encode domain (response lane) (draw i) = StructuredOpening.combine (weights lane) word (draw i)] ≤
      ((cap : ENNReal)/32)^128 := by
  classical
  let hits := Finset.univ.filter fun j => ∀ lane,
    BlockEncoder.encode domain (response lane) j = StructuredOpening.combine (weights lane) word j
  have fits j (hj : j ∈ hits) := (Finset.mem_filter.mp hj).2
  have bound : hits.card ≤ cap := by
    by_contra! large
    obtain ⟨eight, sub, count⟩ := Finset.exists_subset_card_eq (show 8 ≤ hits.card by omega)
    let selected : (Finset.univ : Finset (Fin 32)).powersetCard 8 :=
      ⟨eight, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, count⟩⟩
    let table := ResponseCoefficients.sourceCandidate domain Finset.univ word selected
    have subset : hits ⊆ Finset.univ.filter (fun j => ∀ r, BlockEncoder.encode domain (table r) j = word j r) := by
      intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, separated selected j ?_⟩
      intro lane
      have eqn := ResponseCoefficients.response_eq_aggregate_on_columns domain eight word count table
        (weights lane) (response lane) (ResponseCoefficients.sourceCandidate_fits domain Finset.univ word selected)
        (fun i hi => fits i (sub hi) lane)
      have hit := fits j hj lane
      rwa [eqn, ResponseCoefficients.encode_aggregate] at hit
    exact (Nat.not_le_of_lt large) ((Finset.card_le_card subset).trans (limited table))
  refine (prEvent_mono _ _ (fun draw => ∀ i, draw i ∈ hits) (fun draw ok i =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ok i⟩)).trans ?_
  rw [ColumnOpening.probability_all_draws_in, Fintype.card_fin]
  exact pow_le_pow_left' (ENNReal.div_le_div_right (Nat.cast_le.mpr bound) _) _

open scoped Classical in
/-- The exceptional matrices are charged once even for responses chosen
after the matrix. The cap is imposed only on full source tables. -/
theorem final_test_candidate_cap_exception {Row : Type} [Fintype Row]
    [SampleableType NativeFields.Goldilocks] [SampleableType (Row → NativeFields.Goldilocks)]
    [SampleableType (Fin 4 → Row → NativeFields.Goldilocks)] [SampleableType (Fin 128 → Fin 32)]
    (domain : Fin 32 ↪ NativeFields.Goldilocks)
    (word : Fin 32 → Row → Fin 4 → NativeFields.Goldilocks)
    (cap : ℕ) (minimum : 7 ≤ cap)
    (limited : ∀ table : Row → Fin 8 → Fin 4 → NativeFields.Goldilocks,
      (Finset.univ.filter (fun j => ∀ r, BlockEncoder.encode domain (table r) j = word j r)).card ≤ cap) :
    Pr{let weights ← $ᵗ (Fin 4 → Row → NativeFields.Goldilocks)}[
      ∃ response : Fin 4 → Fin 8 → Fin 4 → NativeFields.Goldilocks,
      ((cap : ENNReal)/32)^128 < Pr{let draw ← $ᵗ (Fin 128 → Fin 32)}[∀ i lane,
        BlockEncoder.encode domain (response lane) (draw i) = StructuredOpening.combine (weights lane) word (draw i)]] ≤
      (1 : ENNReal)/2^227 := by
  classical
  refine (prEvent_mono _ _ _ ?_).trans (final_candidate_weight_bound domain Finset.univ word)
  rintro weights ⟨response, high⟩
  by_contra clear
  apply (not_lt_of_ge (final_test_bound_of_candidate_cap domain word weights response cap minimum limited ?_)) high
  intro selected j table projections r
  by_contra different
  exact clear ⟨selected, j, fun eqn => different (congrFun eqn r), projections⟩

/-- With a fixed canonical table, four fresh Goldilocks test rows detect a
wrong full column even if the draw witnessing disagreement is chosen later. -/
theorem canonical_test_checks_miss_bound {Left : Type} [Fintype Left] {size queries : ℕ}
    [SampleableType NativeFields.Goldilocks] [SampleableType ((Left × Fin 4) → NativeFields.Goldilocks)]
    [SampleableType (Fin 4 → (Left × Fin 4) → NativeFields.Goldilocks)]
    (domain : Fin 32 ↪ NativeFields.Goldilocks) (table : Left → Fin size → Fin 4 → NativeFields.Goldilocks)
    (word : Fin 32 → (Left × Fin 4) → Fin 4 → NativeFields.Goldilocks) :
    let canonical := MatrixOpeningCompleteness.encodedTable (m := 8) domain table
    Pr{let weights ← $ᵗ (Fin 4 → (Left × Fin 4) → NativeFields.Goldilocks)}[
      ∃ draw : Fin queries → Fin 32, MatrixOpeningSecurity.Checks (m := 8) domain word weights
        (MatrixOpeningCompleteness.response weights table) draw ∧ ¬ColumnOpening.Agrees word canonical draw] ≤
      ((2 : ENNReal)^250)⁻¹ := by
  classical
  intro canonical
  have separation := RectangularMatrixOpeningKernel.uniform_weights_miss_some_candidate_column 4 word
    (fun _ : Unit => canonical)
  refine (prEvent_mono _ _ _ ?_).trans (separation.trans ?_)
  · rintro weights ⟨draw, checked, missed⟩
    change ¬∀ i, word (draw i) = canonical (draw i) at missed
    obtain ⟨i, different⟩ := Classical.not_forall.mp missed
    refine ⟨(), draw i, Ne.symm different, fun lane => ?_⟩
    have hit := (checked lane i).symm
    rwa [MatrixOpeningCompleteness.encoded_response] at hit
  · simp only [Fintype.card_unit, Fintype.card_fin, one_mul, Nat.cast_ofNat, NativeFields.goldilocks_card]
    unfold NativeFields.goldilocksModulus
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_inv]

/-- A full-column check against the canonical encoding followed by a fresh
structured opening has a joint bound for every distance from that encoding.
The second query and message may depend on the first draw. -/
theorem reference_then_wrong_matrix {F Left : Type} [Field F] [DecidableEq F] [Fintype Left]
    {b size queries L m : ℕ} [NeZero L] [NeZero b] [SampleableType (Fin queries → Fin L)]
    (domain : Fin L ↪ F) (positive : 0 < m) (enough : m ≤ L) (capacity : size ≤ m*b)
    (table : Left → Fin size → Fin b → F) (word : Fin L → (Left × Fin b) → Fin b → F)
    (left : (Fin queries → Fin L) → Left → Matrix (Fin b) (Fin b) F)
    (right : (Fin queries → Fin L) → Fin size → Matrix (Fin b) (Fin b) F)
    (respond : (Fin queries → Fin L) → ProbComp (Fin b → Fin size → F)) :
    let canonical := MatrixOpeningCompleteness.encodedTable (m := m) domain table
    let next := fun first : Fin queries → Fin L => do
      let msg ← respond first
      let second ← $ᵗ (Fin queries → Fin L)
      pure (first, msg, second)
    Pr{let o ← ($ᵗ (Fin queries → Fin L)) >>= next}[
      ColumnOpening.Agrees word canonical o.1 ∧
      MatrixResponse.finishMessage (right o.1) o.2.1 ≠ matrixEvaluation (left o.1) (right o.1) table ∧
      MatrixOpeningSecurity.Checks (m := m) domain word (MatrixResponse.weights (left o.1)) o.2.1 o.2.2] ≤
      (balanced L (L-m+1) queries : ENNReal) := by
  classical
  intro canonical next
  let delta := hammingDist word canonical
  apply le_trans (prEvent_bind_le_prEvent_mul_of_forall_le _ next (ColumnOpening.Agrees word canonical) _
    (ε := (((L-(L-m+1-delta) : ℕ) : ENNReal)/L)^queries) ?_ ?_)
  · rw [ColumnOpening.probability_eq, Fintype.card_fin]
    exact pair_ennreal L (L-m+1) delta queries (Nat.pos_of_ne_zero (NeZero.ne L)) (by omega)
      (by simpa only [Fintype.card_fin] using (hammingDist_le_card_fintype (x := word) (y := canonical)))
  · intro first hit
    unfold next
    apply prEvent_bind_le_of_forall_le
    intro msg
    by_cases wrong : MatrixResponse.finishMessage (right first) msg ≠ matrixEvaluation (left first) (right first) table
    · simp only [prEvent_norm, hit, true_and]
      exact (prEvent_mono _ _ _ (fun _ h => h.2)).trans
        (MatrixOpeningCompleteness.wrong_checks_near_reference domain positive enough capacity (left first) (right first)
          table word msg delta queries le_rfl wrong)
    · simp only [prEvent_norm, hit, wrong, false_and, true_and, prEvent_false, zero_le]
  · intro first missed
    apply prEvent_eq_zero_of_forall_mem_support
    intro o supported
    simp only [next, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at supported
    obtain ⟨msg, _, second, _, rfl⟩ := supported
    exact fun h => missed h.1

/-- Two incorrect responses against the same nearby reference, with an adaptive second response. -/
theorem wrong_test_then_wrong_matrix {F Left : Type} [Field F] [DecidableEq F] [Fintype Left]
    {b size queries L m : ℕ} [NeZero L] [NeZero b] [SampleableType (Fin queries → Fin L)]
    (domain : Fin L ↪ F) (positive : 0 < m) (enough : m ≤ L) (capacity : size ≤ m*b)
    (table : Left → Fin size → Fin b → F) (word : Fin L → (Left × Fin b) → Fin b → F)
    [DecidableEq ((Left × Fin b) → Fin b → F)]
    (weights : Fin b → (Left × Fin b) → F) (test : Fin b → Fin size → F)
    (wrongTest : test ≠ MatrixOpeningCompleteness.response weights table)
    (radius : ℕ) (near : hammingDist word (MatrixOpeningCompleteness.encodedTable (m := m) domain table) ≤ radius)
    (left : (Fin queries → Fin L) → Left → Matrix (Fin b) (Fin b) F)
    (right : (Fin queries → Fin L) → Fin size → Matrix (Fin b) (Fin b) F)
    (respond : (Fin queries → Fin L) → ProbComp (Fin b → Fin size → F)) :
    let next := fun first : Fin queries → Fin L => do
      let msg ← respond first
      let second ← $ᵗ (Fin queries → Fin L)
      pure (first, msg, second)
    Pr{let o ← ($ᵗ (Fin queries → Fin L)) >>= next}[
      MatrixOpeningSecurity.Checks (m := m) domain word weights test o.1 ∧
      MatrixResponse.finishMessage (right o.1) o.2.1 ≠ matrixEvaluation (left o.1) (right o.1) table ∧
      MatrixOpeningSecurity.Checks (m := m) domain word (MatrixResponse.weights (left o.1)) o.2.1 o.2.2] ≤
      ((((L-(L-m+1-radius) : ℕ) : ENNReal)/L)^queries)^2 := by
  classical
  intro next
  apply le_trans (prEvent_bind_le_prEvent_mul_of_forall_le _ next (MatrixOpeningSecurity.Checks (m := m) domain word weights test) _
    (ε := (((L-(L-m+1-radius) : ℕ) : ENNReal)/L)^queries) ?_ ?_)
  · rw [pow_two]
    exact mul_le_mul_of_nonneg_right (MatrixOpeningCompleteness.wrong_test_response_checks_bound
      domain positive enough capacity weights table word test radius queries near wrongTest) (by positivity)
  · intro first hit
    unfold next
    apply prEvent_bind_le_of_forall_le
    intro msg
    by_cases wrong : MatrixResponse.finishMessage (right first) msg ≠ matrixEvaluation (left first) (right first) table
    · simp only [prEvent_norm, hit, true_and]
      exact (prEvent_mono _ _ _ (fun _ h => h.2)).trans
        (MatrixOpeningCompleteness.wrong_checks_near_reference domain positive enough capacity (left first) (right first)
          table word msg radius queries near wrong)
    · simp only [prEvent_norm, hit, wrong, false_and, true_and, prEvent_false, zero_le]
  · intro first missed
    apply prEvent_eq_zero_of_forall_mem_support
    intro o supported
    simp only [next, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at supported
    obtain ⟨msg, _, second, _, rfl⟩ := supported
    exact fun h => missed h.1

/-- The two-response bound at radius fifteen in the native final-source geometry. -/
theorem final_two_wrong_radius_fifteen :
    ((((32-(32-8+1-15) : ℕ) : ENNReal)/32)^128)^2 ≤ (1 : ENNReal)/2^138 := by
  change (((22 : ENNReal)/32)^128)^2 ≤ _
  have rate : (((22 : NNReal)/32)^128)^2 ≤ (1 : NNReal)/2^138 := by
    rw [← NNReal.coe_le_coe]
    norm_num
  have cast := ENNReal.coe_le_coe.mpr rate
  simpa only [ENNReal.coe_pow, ENNReal.coe_div (by norm_num : (32 : NNReal) ≠ 0),
    ENNReal.coe_div (by positivity : (2 : NNReal)^138 ≠ 0), ENNReal.coe_one, ENNReal.coe_ofNat] using cast

/-- Native final-source geometry: 32 whole columns and eight message blocks. -/
theorem final_source_rate : balanced 32 25 128 ≤ (1 : NNReal)/2^180 := by
  rw [← NNReal.coe_le_coe]
  norm_num [balanced]

/-- Bound the number of distinct positions hit in any fixed set of at
least `minimum` columns. The set may be fixed by an earlier draw. -/
theorem final_known_coverage_of_minimum (known : Finset (Fin 32))
    (minimum quota : ℕ) (enough : minimum ≤ known.card) (fits : quota ≤ minimum)
    [SampleableType (Fin 128 → Fin 32)] :
    Pr{let draw ← $ᵗ (Fin 128 → Fin 32)}[(known ∩ Finset.univ.image draw).card ≤ quota] ≤
      (minimum.choose quota : ENNReal) * ColumnOpening.missBound (Fin 32) 128 (minimum - quota) := by
  classical
  obtain ⟨selected, selectedKnown, size⟩ := Finset.exists_subset_card_eq enough
  have mono (draw : Fin 128 → Fin 32) (few : (known ∩ Finset.univ.image draw).card ≤ quota) :
      (selected ∩ Finset.univ.image draw).card ≤ quota := by
    have subset : selected ∩ Finset.univ.image draw ⊆ known ∩ Finset.univ.image draw := by
      intro position member
      exact Finset.mem_inter.mpr ⟨selectedKnown (Finset.mem_inter.mp member).1, (Finset.mem_inter.mp member).2⟩
    have card := Finset.card_le_card subset
    omega
  have coverage := ColumnOpening.too_few_known_draws_le selected quota 128 (by rw [size]; exact fits)
  exact (prEvent_mono _ _ _ mono).trans (by simpa only [size] using coverage)

/-- Twenty-five fitting checkpoint columns suffice for the 128-draw
coverage term to stay below two to the minus 133. -/
theorem final_known_coverage (known : Finset (Fin 32)) (enough : 25 ≤ known.card)
    [SampleableType (Fin 128 → Fin 32)] :
    Pr{let draw ← $ᵗ (Fin 128 → Fin 32)}[(known ∩ Finset.univ.image draw).card < 8] ≤
      (1 : ENNReal) / 2 ^ 133 := by
  have coverage := final_known_coverage_of_minimum known 25 7 enough (by decide)
  have rationalBound : (Nat.choose 25 7 : NNReal) * miss 32 128 18 ≤ (1 : NNReal) / 2 ^ 133 := by
    rw [← NNReal.coe_le_coe]
    norm_num [miss, show Nat.choose 25 7 = 480700 by decide]
  have rate := ENNReal.coe_le_coe.mpr rationalBound
  simp only [ENNReal.coe_mul, ENNReal.coe_natCast, coe_miss 32 128 18 (by decide),
    ENNReal.coe_div (by positivity : (2 : NNReal) ^ 133 ≠ 0), ENNReal.coe_one,
    ENNReal.coe_pow, ENNReal.coe_ofNat] at rate
  simpa only [Nat.lt_succ_iff] using coverage.trans (by
    simpa only [ColumnOpening.missBound, Fintype.card_fin] using rate)

/-- At most thirteen distinct columns among 128 ordered final draws. -/
theorem final_support_at_most_thirteen [SampleableType (Fin 128 → Fin 32)] :
    Pr{let draw ← $ᵗ (Fin 128 → Fin 32)}[(Finset.univ.image draw).card ≤ 13] ≤
      (1 : ENNReal) / 2 ^ 137 := by
  have coverage := final_known_coverage_of_minimum Finset.univ 32 13 (by simp) (by decide)
  have rationalBound : (Nat.choose 32 13 : NNReal) * miss 32 128 19 ≤ (1 : NNReal) / 2 ^ 137 := by
    rw [← NNReal.coe_le_coe]
    norm_num [miss, show Nat.choose 32 13 = 347373600 by decide]
  have rate := ENNReal.coe_le_coe.mpr rationalBound
  simp only [ENNReal.coe_mul, ENNReal.coe_natCast, coe_miss 32 128 19 (by decide),
    ENNReal.coe_div (by positivity : (2 : NNReal) ^ 137 ≠ 0), ENNReal.coe_one,
    ENNReal.coe_pow, ENNReal.coe_ofNat] at rate
  simpa only [Finset.univ_inter] using coverage.trans (by
    simpa only [ColumnOpening.missBound, Fintype.card_fin] using rate)

/-- Below the retry cutoff, the first fresh stream itself has a rare
small draw set. -/
theorem final_first_draw_below_cutoff [SampleableType (Fin 128 → Fin 32)] :
    Pr{let draw ← $ᵗ (Fin 128 → Fin 32)}[(Finset.univ.image draw).card < 19] ≤
      (1 : ENNReal) / 2 ^ 77 := by
  have coverage := final_known_coverage_of_minimum Finset.univ 32 18 (by simp) (by decide)
  have rationalBound : (Nat.choose 32 18 : NNReal) * miss 32 128 14 ≤ (1 : NNReal) / 2 ^ 77 := by
    rw [← NNReal.coe_le_coe]
    norm_num [miss, show Nat.choose 32 18 = 471435600 by decide]
  have rate := ENNReal.coe_le_coe.mpr rationalBound
  simp only [ENNReal.coe_mul, ENNReal.coe_natCast, coe_miss 32 128 14 (by decide),
    ENNReal.coe_div (by positivity : (2 : NNReal) ^ 77 ≠ 0), ENNReal.coe_one,
    ENNReal.coe_pow, ENNReal.coe_ofNat] at rate
  simpa only [Finset.univ_inter, Nat.lt_succ_iff] using coverage.trans (by
    simpa only [ColumnOpening.missBound, Fintype.card_fin] using rate)

/-- When the first draw set is already fixed and has at least 19 columns,
a fresh second stream seldom shares fewer than eight columns with it. -/
theorem final_second_draw_above_cutoff (first : Fin 128 → Fin 32)
    (enough : 19 ≤ (Finset.univ.image first).card) [SampleableType (Fin 128 → Fin 32)] :
    Pr{let draw ← $ᵗ (Fin 128 → Fin 32)}[
      (Finset.univ.image first ∩ Finset.univ.image draw).card < 8] ≤
      (1 : ENNReal) / 2 ^ 71 := by
  have coverage := final_known_coverage_of_minimum (Finset.univ.image first) 19 7 enough (by decide)
  have rationalBound : (Nat.choose 19 7 : NNReal) * miss 32 128 12 ≤ (1 : NNReal) / 2 ^ 71 := by
    rw [← NNReal.coe_le_coe]
    norm_num [miss, show Nat.choose 19 7 = 50388 by decide]
  have rate := ENNReal.coe_le_coe.mpr rationalBound
  simp only [ENNReal.coe_mul, ENNReal.coe_natCast, coe_miss 32 128 12 (by decide),
    ENNReal.coe_div (by positivity : (2 : NNReal) ^ 71 ≠ 0), ENNReal.coe_one,
    ENNReal.coe_pow, ENNReal.coe_ofNat] at rate
  simpa only [Nat.lt_succ_iff] using coverage.trans (by
    simpa only [ColumnOpening.missBound, Fintype.card_fin] using rate)

/-- Once all but seven available columns fit the fixed batch candidate,
the native final extraction needs eight distinct fitting hits except
with probability at most two to the minus 133. -/
theorem final_fitting_available_coverage {Position : Type} [Fintype Position] [DecidableEq Position]
    (known fitting : Finset Position) (domainSize : Fintype.card Position = 32)
    (queries : ℕ) (queryCount : queries = 128)
    (included : fitting ⊆ known) (enough : 7 ≤ fitting.card)
    (fewNonfitting : (known \ fitting).card ≤ 7)
    [SampleableType (Fin queries → Position)] :
    Pr{let draw ← $ᵗ (Fin queries → Position)}[
      (∀ i, draw i ∈ known) ∧ (fitting ∩ Finset.univ.image draw).card < 8] ≤
      (1 : ENNReal) / 2 ^ 133 := by
  subst queries
  have bound := ColumnOpening.too_few_fitting_available_draws_le known fitting 7 128 enough
  rw [domainSize] at bound
  have availableSize : known.card ≤ 32 := by simpa only [domainSize] using Finset.card_le_univ known
  have fittingSize := Finset.card_le_card included
  have partition := Finset.card_sdiff_of_subset included
  have term_le (k p : ℕ) (cardBound : fitting.card ≤ k) (drawBound : (known \ fitting).card + 7 ≤ p) :
      (fitting.card.choose 7 : ENNReal) *
          ((((known \ fitting).card + 7 : ℕ) : ENNReal) / 32)^128 ≤
        (k.choose 7 : ENNReal) * ((p : ENNReal) / 32)^128 :=
    mul_le_mul' (Nat.cast_le.mpr (Nat.choose_le_choose 7 cardBound))
      (pow_le_pow_left₀ zero_le (ENNReal.div_le_div_right (Nat.cast_le.mpr drawBound) _) _)
  have rate₁ : (Nat.choose 25 7 : NNReal) * ((14 : NNReal) / 32)^128 ≤ (1 : NNReal) / 2^133 := by
    rw [← NNReal.coe_le_coe]
    norm_num [show Nat.choose 25 7 = 480700 by decide]
  have rate₂ : (Nat.choose 32 7 : NNReal) * ((13 : NNReal) / 32)^128 ≤ (1 : NNReal) / 2^133 := by
    rw [← NNReal.coe_le_coe]
    norm_num [show Nat.choose 32 7 = 3365856 by decide]
  have rate₁' := ENNReal.coe_le_coe.mpr rate₁
  have rate₂' := ENNReal.coe_le_coe.mpr rate₂
  simp only [ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_pow, ENNReal.coe_one,
    ENNReal.coe_ofNat, ENNReal.coe_div (by norm_num : (32 : NNReal) ≠ 0),
    ENNReal.coe_div (by positivity : (2 : NNReal)^133 ≠ 0)] at rate₁' rate₂'
  have rate : (fitting.card.choose 7 : ENNReal) *
      ((((known \ fitting).card + 7 : ℕ) : ENNReal) / 32)^128 ≤ (1 : ENNReal) / 2^133 := by
    by_cases small : fitting.card ≤ 25
    · exact (term_le 25 14 small (by omega)).trans (by simpa only [Nat.cast_ofNat] using rate₁')
    · exact (term_le 32 13 (by omega) (by omega)).trans (by simpa only [Nat.cast_ofNat] using rate₂')
  simpa only [Nat.lt_succ_iff] using bound.trans rate

set_option exponentiation.threshold 512 in
/-- A small distinct support is rare for the final batched 128 draws. -/
theorem final_distinct_draws_coverage {Position : Type} [Fintype Position] [DecidableEq Position]
    (domainSize : Fintype.card Position = 32) (queries : ℕ) (queryCount : queries = 128)
    [SampleableType (Fin queries → Position)] :
    Pr{let draw ← $ᵗ (Fin queries → Position)}[(Finset.univ.image draw).card < 8] ≤
      (1 : ENNReal) / 2 ^ 258 := by
  subst queries
  have coverage := ColumnOpening.too_few_known_draws_le (Finset.univ : Finset Position) 7 128
    (by rw [Finset.card_univ, domainSize]; decide)
  have rationalBound : (Nat.choose 32 7 : NNReal) * miss 32 128 25 ≤ (1 : NNReal) / 2 ^ 258 := by
    rw [← NNReal.coe_le_coe]
    norm_num [miss, show Nat.choose 32 7 = 3365856 by decide]
  have rate := ENNReal.coe_le_coe.mpr rationalBound
  simp only [ENNReal.coe_mul, ENNReal.coe_natCast, coe_miss 32 128 25 (by decide),
    ENNReal.coe_div (by positivity : (2 : NNReal) ^ 258 ≠ 0), ENNReal.coe_one,
    ENNReal.coe_pow, ENNReal.coe_ofNat] at rate
  simpa only [Finset.univ_inter, Nat.lt_succ_iff] using coverage.trans (by
    simpa only [Finset.card_univ, domainSize, ColumnOpening.missBound] using rate)

set_option exponentiation.threshold 512 in
/-- If accepted draws must all come from the known set, too few known
columns implies too few distinct columns overall. This bound is uniform
in the size of the known set. -/
theorem final_available_draws_coverage (known : Finset (Fin 32))
    [SampleableType (Fin 128 → Fin 32)] :
    Pr{let draw ← $ᵗ (Fin 128 → Fin 32)}[
      (∀ index, draw index ∈ known) ∧ (known ∩ Finset.univ.image draw).card < 8] ≤
      (1 : ENNReal) / 2 ^ 258 := by
  classical
  have mono (draw : Fin 128 → Fin 32)
      (few : (∀ i, draw i ∈ known) ∧ (known ∩ Finset.univ.image draw).card < 8) :
      (Finset.univ.image draw).card < 8 := by
    have included : Finset.univ.image draw ⊆ known := by
      intro position present
      obtain ⟨index, _, rfl⟩ := Finset.mem_image.mp present
      exact few.1 index
    have same : known ∩ Finset.univ.image draw = Finset.univ.image draw :=
      Finset.inter_eq_right.mpr included
    have bound := few.2
    rw [same] at bound
    exact bound
  exact (prEvent_mono _ _ _ mono).trans
    (final_distinct_draws_coverage (Position := Fin 32) (Fintype.card_fin _) 128 rfl)

set_option exponentiation.threshold 512 in
/-- Two fresh ordered final-opening draws share at least eight distinct
columns except with the stated probability. -/
theorem final_shared_draws_coverage [SampleableType (Fin 128 → Fin 32)] :
    Pr{let first ← $ᵗ (Fin 128 → Fin 32)
       let second ← $ᵗ (Fin 128 → Fin 32)}[
      (Finset.univ.image first ∩ Finset.univ.image second).card < 8] ≤
      (1 : ENNReal) / 2 ^ 135 := by
  classical
  let exceptions := (Finset.univ : Finset (Fin 32)).powersetCard 7
  let Cover := Σ e : exceptions, ↥((Finset.univ \ e.val).powerset)
  let firstSet (c : Cover) := c.1.val ∪ c.2.val
  let secondSet (c : Cover) := Finset.univ \ c.2.val
  let inside (s : Finset (Fin 32)) (draw : Fin 128 → Fin 32) := ∀ i, draw i ∈ s
  have marginal (s : Finset (Fin 32)) :
      Pr{let draw ← $ᵗ (Fin 128 → Fin 32)}[inside s draw] =
        (((s.card : ℕ) : ENNReal) / 32)^128 := by
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using
      ColumnOpening.probability_all_draws_in s 128
  let sampler : ProbComp ((Fin 128 → Fin 32) × (Fin 128 → Fin 32)) := do
    let first ← $ᵗ (Fin 128 → Fin 32)
    let second ← $ᵗ (Fin 128 → Fin 32)
    pure (first, second)
  let event (c : Cover) (draw : (Fin 128 → Fin 32) × (Fin 128 → Fin 32)) :=
    inside (firstSet c) draw.1 ∧ inside (secondSet c) draw.2
  -- Only covers of the stated size contribute to the union.
  let valid (c : Cover) (draw : (Fin 128 → Fin 32) × (Fin 128 → Fin 32)) :=
    (firstSet c).card + (secondSet c).card = 39 ∧ event c draw
  have included (draw : (Fin 128 → Fin 32) × (Fin 128 → Fin 32))
      (few : (Finset.univ.image draw.1 ∩ Finset.univ.image draw.2).card < 8) :
      ∃ c, valid c draw := by
    obtain ⟨e, a, first, second, total⟩ := ColumnSampling.exists_shared_exception_split
      (Finset.univ.image draw.1) (Finset.univ.image draw.2) 7
      (by simp) (by omega)
    exact ⟨⟨e,a⟩, by simpa only [Fintype.card_fin] using total,
      fun i => first (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩),
      fun i => second (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩
  have bound (c : Cover) : Pr{let draw ← sampler}[valid c draw] ≤ (balanced 32 25 128 : ENNReal) := by
    by_cases total : (firstSet c).card + (secondSet c).card = 39
    · let next (first : Fin 128 → Fin 32) : ProbComp _ := do
        let second ← $ᵗ (Fin 128 → Fin 32)
        pure (first, second)
      have product := prEvent_bind_le_prEvent_mul_of_forall_le
        ($ᵗ (Fin 128 → Fin 32)) next (inside (firstSet c))
        (valid c)
        (fun first hit => by
          simpa only [next, valid, event, total, hit, true_and, prEvent_norm] using (marginal (secondSet c)).le)
        (fun first missed => by
          simp only [next, valid, event, missed, false_and, and_false, prEvent_norm]
          exact prEvent_eq_zero_of_forall_not _ _ (fun _ => id))
      rw [marginal] at product
      have firstBound : (firstSet c).card ≤ 32 := by
        simpa using Finset.card_le_univ (firstSet c)
      have secondBound : (secondSet c).card ≤ 32 := by
        simpa using Finset.card_le_univ (secondSet c)
      have firstEq : 32 - (32 - (firstSet c).card) = (firstSet c).card := by omega
      have secondEq : 32 - (25 - (32 - (firstSet c).card)) = (secondSet c).card := by omega
      have balance := pair_ennreal 32 25 (32 - (firstSet c).card) 128
        (by decide) (by decide) (by omega)
      rw [firstEq, secondEq] at balance
      simpa only [sampler, next, prEvent_norm] using product.trans balance
    · exact (prEvent_eq_zero_of_forall_not sampler (valid c) (fun _ h => total h.1)).le.trans zero_le
  have union := prEvent_exists_le_card_mul sampler valid bound
  have card : Fintype.card Cover = Nat.choose 32 7 * 2^25 := by
    have fibre (e : exceptions) : ((Finset.univ \ e.val).powerset).card = 2^25 := by
      have size := (Finset.mem_powersetCard.mp e.property).2
      rw [Finset.card_powerset, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, size]
    simp only [Cover, Fintype.card_sigma, Fintype.card_coe, fibre, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, exceptions, Finset.card_powersetCard, Fintype.card_fin, Nat.cast_id]
  rw [card] at union
  have rate : ((Nat.choose 32 7 * 2^25 : ℕ) : NNReal) * balanced 32 25 128 ≤
      (1 : NNReal) / 2^135 := by
    rw [← NNReal.coe_le_coe]
    norm_num [balanced, show Nat.choose 32 7 = 3365856 by decide]
  have cast := ENNReal.coe_le_coe.mpr rate
  simp only [ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_div (by positivity :
    (2 : NNReal)^135 ≠ 0), ENNReal.coe_one, ENNReal.coe_pow, ENNReal.coe_ofNat] at cast
  simpa only [sampler, prEvent_norm] using
    (prEvent_mono sampler _ _ included).trans (union.trans cast)

/-- Main-source geometry gives a weaker joint rate, which must remain visible. -/
theorem main_source_rate : balanced 512 257 128 ≤ (1 : NNReal)/2^106 := by
  rw [← NNReal.coe_le_coe]
  norm_num [balanced]

open OracleComp in
/-- Repeating a fixed nine-disagreement opening twice still exceeds the
128-bit target, even with independent challenges on the second opening. -/
theorem final_same_candidate_nine {Symbol : Type} [DecidableEq Symbol]
    (raw claimed : Fin 32 → Symbol) (nine : hammingDist raw claimed = 9)
    [SampleableType (Fin 128 → Fin 32)] :
    let both := Pr{let first ← $ᵗ (Fin 128 → Fin 32)
                   let second ← $ᵗ (Fin 128 → Fin 32)}[
      ColumnOpening.Agrees raw claimed second ∧ ColumnOpening.Agrees raw claimed first]
    both = ((23 : ENNReal)/32)^128 * ((23 : ENNReal)/32)^128 ∧
      ((2 : ENNReal)^128)⁻¹ < both := by
  classical
  intro both
  have one := ColumnOpening.probability_eq raw claimed 128
  rw [nine, Fintype.card_fin] at one
  change _ = ((23 : ENNReal)/32)^128 at one
  have exactRate : both = ((23 : ENNReal)/32)^128 * ((23 : ENNReal)/32)^128 := by
    exact (prEvent_bind_and_eq_mul ($ᵗ (Fin 128 → Fin 32)) (fun _ => $ᵗ (Fin 128 → Fin 32))
      (ColumnOpening.Agrees raw claimed) (ColumnOpening.Agrees raw claimed) (fun _ => one)).trans
      (congrArg (fun mass => ((23 : ENNReal)/32)^128 * mass) one)
  refine ⟨exactRate, ?_⟩
  rw [exactRate, ← mul_pow]
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_inv]

/-- If the final word is within nine columns of a fixed codeword, an opening
against any different fixed codeword already costs a full 128 bits. -/
theorem final_distinct_codeword_of_nine {F : Type} [Field F] [DecidableEq F]
    (domain : Fin 32 ↪ F) (raw candidate claimed : Fin 32 → Fin 4 → F)
    (candidateC : candidate ∈ BlockCode.code domain 8 4)
    (claimedC : claimed ∈ BlockCode.code domain 8 4) (apart : candidate ≠ claimed)
    (near : hammingDist raw candidate ≤ 9) [SampleableType (Fin 128 → Fin 32)] :
    Pr{let draw ← $ᵗ (Fin 128 → Fin 32)}[ColumnOpening.Agrees raw claimed draw] ≤
      ((2 : ENNReal)^128)⁻¹ := by
  have far := CommonSource.falseResponse_distance (BlockCode.code domain 8 4) 9
    raw candidate claimed candidateC claimedC apart near
  rw [BlockCode.minDist domain 8 4 (by decide), Fintype.card_fin] at far
  have bound := ColumnOpening.probability_le raw claimed 128 16 far
  rw [Fintype.card_fin] at bound
  refine bound.trans ?_
  change ((16 : ENNReal)/32)^128 ≤ _
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_inv]

theorem final_source_bound (domain : Fin 32 ↪ NativeFields.Goldilocks)
    (raw first : Fin 32 → Fin 4 → NativeFields.Goldilocks)
    (codedFirst : first ∈ BlockCode.code domain 8 4) [SampleableType (Fin 128 → Fin 32)]
    (respond : (Fin 128 → Fin 32) → ProbComp (Fin 32 → Fin 4 → NativeFields.Goldilocks)) :
    Pr{let accepted ← AdaptiveTwoOpeningColumns.experiment (BlockCode.code domain 8 4) raw first 128 128 respond}[accepted] ≤
      (1 : ENNReal)/2^180 := by
  have distance : Code.minDist (BlockCode.code domain 8 4 : Set (Fin 32 → Fin 4 → NativeFields.Goldilocks)) = 25 := by
    simpa only [Fintype.card_fin] using BlockCode.minDist domain 8 4 (by decide +kernel)
  have bound := adaptive_bound (BlockCode.code domain 8 4) raw first codedFirst 128 respond
  simp only [Fintype.card_fin,distance] at bound
  have cast := ENNReal.coe_le_coe.mpr final_source_rate
  have rate : (balanced 32 25 128 : ENNReal) ≤ (1 : ENNReal)/2^180 := by
    simpa only [ENNReal.coe_div (by positivity : (2 : NNReal)^180 ≠ 0),ENNReal.coe_one,
      ENNReal.coe_pow,ENNReal.coe_ofNat] using cast
  exact bound.trans rate

theorem main_source_bound (domain : Fin 512 ↪ NativeFields.Goldilocks)
    (raw first : Fin 512 → Fin 4 → NativeFields.Goldilocks)
    (codedFirst : first ∈ BlockCode.code domain 256 4) [SampleableType (Fin 128 → Fin 512)]
    (respond : (Fin 128 → Fin 512) → ProbComp (Fin 512 → Fin 4 → NativeFields.Goldilocks)) :
    Pr{let accepted ← AdaptiveTwoOpeningColumns.experiment (BlockCode.code domain 256 4) raw first 128 128 respond}[accepted] ≤
      (1 : ENNReal)/2^106 := by
  have distance : Code.minDist (BlockCode.code domain 256 4 : Set (Fin 512 → Fin 4 → NativeFields.Goldilocks)) = 257 := by
    simpa only [Fintype.card_fin] using BlockCode.minDist domain 256 4 (by decide +kernel)
  have bound := adaptive_bound (BlockCode.code domain 256 4) raw first codedFirst 128 respond
  simp only [Fintype.card_fin,distance] at bound
  have cast := ENNReal.coe_le_coe.mpr main_source_rate
  have rate : (balanced 512 257 128 : ENNReal) ≤ (1 : ENNReal)/2^106 := by
    simpa only [ENNReal.coe_div (by positivity : (2 : NNReal)^106 ≠ 0),ENNReal.coe_one,
      ENNReal.coe_pow,ENNReal.coe_ofNat] using cast
  exact bound.trans rate

open AdaptiveTwoOpeningColumns (disagreementColumns)

open scoped Classical in
/-- The equal-quota budget applies to the weighted incompatibility event. -/
theorem weighted_adaptive_bound {F Row First Second Position Symbol : Type} [Field F]
    [Fintype Position] [Nonempty Position] [DecidableEq Symbol]
    [Fintype Row] [Fintype First] [Fintype Second] [AddCommGroup Symbol] [Module F Symbol]
    (C : Submodule F (Position → Symbol)) (raw : Row → Position → Symbol)
    (firstWeight : First → Row → F) (first : First → C)
    (queries : ℕ)
    [SampleableType (Fin queries → Position)]
    (respond : (Fin queries → Position) → ProbComp ((Second → Row → F) × (Second → C))) :
    Pr{let draw₁ ← $ᵗ (Fin queries → Position)
       let second ← respond draw₁
       let draw₂ ← $ᵗ (Fin queries → Position)}[
      (∀ i, draw₁ i ∉ disagreementColumns C raw firstWeight first) ∧
      (¬ ∃ source : Row → C,
        (∀ i, (∑ r, firstWeight i r • source r) = first i) ∧
        (∀ i, (∑ r, second.1 i r • source r) = second.2 i)) ∧
      (∀ i, draw₂ i ∉ disagreementColumns C raw second.1 second.2)] ≤
      (balanced (Fintype.card Position) (Code.minDist (C : Set (Position → Symbol))) queries : ENNReal) := by
  have codeBound := Code.dist_le_card (C : Set (Position → Symbol))
  rw [Code.dist_eq_minDist] at codeBound
  exact (AdaptiveTwoOpeningColumns.weighted_product_bound C raw firstWeight first queries queries respond).trans
    (pair_ennreal _ _ _ queries Fintype.card_pos codeBound (Finset.card_le_univ _))

open scoped Classical in
theorem weighted_final_source_bound {Row First Second : Type}
    [Fintype Row] [Fintype First] [Fintype Second]
    (domain : Fin 32 ↪ NativeFields.Goldilocks)
    (raw : Row → Fin 32 → Fin 4 → NativeFields.Goldilocks)
    (firstWeight : First → Row → NativeFields.Goldilocks)
    (first : First → BlockCode.code domain 8 4)
    [SampleableType (Fin 128 → Fin 32)]
    (respond : (Fin 128 → Fin 32) →
      ProbComp ((Second → Row → NativeFields.Goldilocks) × (Second → BlockCode.code domain 8 4))) :
    Pr{let draw₁ ← $ᵗ (Fin 128 → Fin 32)
       let second ← respond draw₁
       let draw₂ ← $ᵗ (Fin 128 → Fin 32)}[
      (∀ i, draw₁ i ∉ disagreementColumns (BlockCode.code domain 8 4) raw firstWeight first) ∧
      (¬ ∃ source : Row → BlockCode.code domain 8 4,
        (∀ i, (∑ r, firstWeight i r • source r) = first i) ∧
        (∀ i, (∑ r, second.1 i r • source r) = second.2 i)) ∧
      (∀ i, draw₂ i ∉ disagreementColumns (BlockCode.code domain 8 4) raw second.1 second.2)] ≤
      (1 : ENNReal)/2^180 := by
  have distance : Code.minDist (BlockCode.code domain 8 4 :
      Set (Fin 32 → Fin 4 → NativeFields.Goldilocks)) = 25 := by
    simpa only [Fintype.card_fin] using BlockCode.minDist domain 8 4 (by decide +kernel)
  have bound := weighted_adaptive_bound (BlockCode.code domain 8 4) raw firstWeight first 128 respond
  simp only [Fintype.card_fin, distance] at bound
  have cast := ENNReal.coe_le_coe.mpr final_source_rate
  exact bound.trans (by
    simpa only [ENNReal.coe_div (by positivity : (2 : NNReal)^180 ≠ 0), ENNReal.coe_one,
      ENNReal.coe_pow, ENNReal.coe_ofNat] using cast)

open scoped Classical in
theorem weighted_main_source_bound {Row First Second : Type}
    [Fintype Row] [Fintype First] [Fintype Second]
    (domain : Fin 512 ↪ NativeFields.Goldilocks)
    (raw : Row → Fin 512 → Fin 4 → NativeFields.Goldilocks)
    (firstWeight : First → Row → NativeFields.Goldilocks)
    (first : First → BlockCode.code domain 256 4)
    [SampleableType (Fin 128 → Fin 512)]
    (respond : (Fin 128 → Fin 512) →
      ProbComp ((Second → Row → NativeFields.Goldilocks) × (Second → BlockCode.code domain 256 4))) :
    Pr{let draw₁ ← $ᵗ (Fin 128 → Fin 512)
       let second ← respond draw₁
       let draw₂ ← $ᵗ (Fin 128 → Fin 512)}[
      (∀ i, draw₁ i ∉ disagreementColumns (BlockCode.code domain 256 4) raw firstWeight first) ∧
      (¬ ∃ source : Row → BlockCode.code domain 256 4,
        (∀ i, (∑ r, firstWeight i r • source r) = first i) ∧
        (∀ i, (∑ r, second.1 i r • source r) = second.2 i)) ∧
      (∀ i, draw₂ i ∉ disagreementColumns (BlockCode.code domain 256 4) raw second.1 second.2)] ≤
      (1 : ENNReal)/2^106 := by
  have distance : Code.minDist (BlockCode.code domain 256 4 :
      Set (Fin 512 → Fin 4 → NativeFields.Goldilocks)) = 257 := by
    simpa only [Fintype.card_fin] using BlockCode.minDist domain 256 4 (by decide +kernel)
  have bound := weighted_adaptive_bound (BlockCode.code domain 256 4) raw firstWeight first 128 respond
  simp only [Fintype.card_fin, distance] at bound
  have cast := ENNReal.coe_le_coe.mpr main_source_rate
  exact bound.trans (by
    simpa only [ENNReal.coe_div (by positivity : (2 : NNReal)^106 ≠ 0), ENNReal.coe_one,
      ENNReal.coe_pow, ENNReal.coe_ofNat] using cast)

end
end FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns
