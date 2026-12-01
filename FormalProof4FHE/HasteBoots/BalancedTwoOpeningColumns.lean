module
public import FormalProof4FHE.HasteBoots.AdaptiveTwoOpeningColumns
public import FormalProof4FHE.HasteBoots.NativeFields
public import FormalProof4FHE.HasteBoots.RectangularMatrixOpeningKernel
@[expose] public section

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
