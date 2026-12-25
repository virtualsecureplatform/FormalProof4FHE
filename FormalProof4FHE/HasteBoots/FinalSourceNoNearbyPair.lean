module
public import FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns
@[expose] public section

set_option linter.concreteInstances false

/-! Two openings which fit the same recovered word can identify a common
coefficient table through eight distinct shared columns. If the checkpoint
has no nearby table, both draws have missed a common eight-column set. -/
namespace FormalProof4FHE.HasteBoots.FinalSourceNoNearbyPair
open ProbabilityTheory OracleSpec OracleComp
noncomputable section

abbrev Position := Fin 32
abbrev Draw := Fin 128 → Position

def MissesEight (first second : Draw) : Prop :=
  ∃ omitted : (Finset.univ : Finset Position).powersetCard 8,
    (∀ index, first index ∉ omitted.val) ∧ ∀ index, second index ∉ omitted.val

theorem common_coefficients {F Row : Type} [Field F] {width : ℕ}
    (domain : Position ↪ F) (raw : Position → Row → Fin width → F)
    (left right : Row → Fin 8 → Fin width → F) (first second : Draw)
    (firstFit : ∀ i row, BlockEncoder.encode domain (left row) (first i) = raw (first i) row)
    (secondFit : ∀ i row, BlockEncoder.encode domain (right row) (second i) = raw (second i) row)
    (enough : 8 ≤ (Finset.univ.image first ∩ Finset.univ.image second).card) :
    left = right := by
  obtain ⟨shared, included, size⟩ := Finset.exists_subset_card_eq enough
  obtain ⟨_, _, unique⟩ := ResponseCoefficients.existsUnique_source_on_columns domain shared raw size
  have fits (draw : Draw) (source : Row → Fin 8 → Fin width → F)
      (covers : shared ⊆ Finset.univ.image draw)
      (each : ∀ i row, BlockEncoder.encode domain (source row) (draw i) = raw (draw i) row) :
      ∀ position ∈ shared, ∀ row, BlockEncoder.encode domain (source row) position = raw position row := by
    intro position member row
    obtain ⟨index, _, rfl⟩ := Finset.mem_image.mp (covers member)
    exact each index row
  exact (unique left (fits first left (fun _ h => (Finset.mem_inter.mp (included h)).1) firstFit)).trans
    (unique right (fits second right (fun _ h => (Finset.mem_inter.mp (included h)).2) secondFit)).symm

theorem misses_eight {F Row : Type} [Field F] {width : ℕ}
    (domain : Position ↪ F) (known : Finset Position) (raw : Position → Row → Fin width → F)
    (left right : Row → Fin 8 → Fin width → F) (first second : Draw)
    (firstFit : ∀ i row, BlockEncoder.encode domain (left row) (first i) = raw (first i) row)
    (secondFit : ∀ i row, BlockEncoder.encode domain (right row) (second i) = raw (second i) row)
    (enough : 8 ≤ (Finset.univ.image first ∩ Finset.univ.image second).card)
    (noNearby : ResponseCoefficients.nearbySource (m := 8) domain known raw 7 = none) :
    MissesEight first second := by
  classical
  have equal := common_coefficients domain raw left right first second firstFit secondFit enough
  subst right
  let bad := ResponseCoefficients.sourceDiscrepancies domain known raw left
  have tooMany : 8 ≤ bad.card := by
    by_contra! few
    have existsNear : ∃ source : Row → Fin 8 → Fin width → F,
        (ResponseCoefficients.sourceDiscrepancies domain known raw source).card ≤ 7 :=
      ⟨left, Nat.le_of_lt_succ few⟩
    unfold ResponseCoefficients.nearbySource at noNearby
    rw [dite_eq_left existsNear] at noNearby
    have impossible : true = false := congrArg Option.isSome noNearby
    cases impossible
  obtain ⟨omitted, contained, size⟩ := Finset.exists_subset_card_eq tooMany
  have avoids (draw : Draw)
      (fits : ∀ i row, BlockEncoder.encode domain (left row) (draw i) = raw (draw i) row) :
      ∀ i, draw i ∉ omitted := by
    intro i mem
    have different := contained mem
    simp only [bad, ResponseCoefficients.sourceDiscrepancies, Finset.mem_filter] at different
    obtain ⟨_, row, mismatch⟩ := different
    exact mismatch (fits i row)
  exact ⟨⟨omitted, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, size⟩⟩, avoids first firstFit, avoids second secondFit⟩

set_option exponentiation.threshold 512 in
/-- Two independent ordered draws miss some common eight-column set with
probability at most two to the minus 82. -/
theorem uniform_misses_eight [SampleableType Draw] :
    Pr{let first ← $ᵗ Draw
       let second ← $ᵗ Draw}[MissesEight first second] ≤ (1 : ENNReal) / 2^82 := by
  classical
  let Choices := ↥((Finset.univ : Finset Position).powersetCard 8)
  let sampler : ProbComp (Draw × Draw) := do
    let first ← $ᵗ Draw
    let second ← $ᵗ Draw
    pure (first, second)
  let stays (c : Choices) (draw : Draw) := ∀ i, draw i ∈ (Finset.univ \ c.val : Finset Position)
  let event (c : Choices) (draw : Draw × Draw) := stays c draw.1 ∧ stays c draw.2
  have one (c : Choices) : Pr{let draw ← $ᵗ Draw}[stays c draw] = ((24 : ENNReal)/32)^128 := by
    have size := (Finset.mem_powersetCard.mp c.property).2
    unfold stays
    rw [ColumnOpening.probability_all_draws_in, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, size]
    rfl
  have bound (c : Choices) : Pr{let draw ← sampler}[event c draw] ≤ ((24 : ENNReal)/32)^256 := by
    let next (first : Draw) : ProbComp (Draw × Draw) := do
      let second ← $ᵗ Draw
      pure (first, second)
    have product := prEvent_bind_le_prEvent_mul_of_forall_le ($ᵗ Draw) next (stays c) (event c)
      (fun first yes => by simpa only [next, event, yes, true_and, prEvent_norm] using (one c).le)
      (fun first no => by
        simp only [next, event, no, false_and, prEvent_norm]
        exact prEvent_eq_zero_of_forall_not _ _ (fun _ => id))
    rw [one, ←pow_add] at product
    exact product
  have union := prEvent_exists_le_card_mul sampler event bound
  have included (draw : Draw × Draw) (miss : MissesEight draw.1 draw.2) : ∃ c, event c draw := by
    obtain ⟨c, first, second⟩ := miss
    exact ⟨c, fun i => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, first i⟩,
      fun i => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, second i⟩⟩
  have count : Fintype.card Choices = Nat.choose 32 8 := by
    simp only [Choices, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have rate : (Nat.choose 32 8 : NNReal) * ((24 : NNReal)/32)^256 ≤ (1 : NNReal)/2^82 := by
    rw [← NNReal.coe_le_coe]
    norm_num [show Nat.choose 32 8 = 10518300 by decide]
  have cast := ENNReal.coe_le_coe.mpr rate
  simp only [ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_pow, ENNReal.coe_one, ENNReal.coe_ofNat,
    ENNReal.coe_div (by norm_num : (32 : NNReal) ≠ 0), ENNReal.coe_div (by positivity : (2 : NNReal)^82 ≠ 0)] at cast
  rw [count] at union
  simpa only [sampler, prEvent_norm] using (prEvent_mono sampler _ _ included).trans (union.trans cast)

/-- An independent pair of final-source draws seldom admits fitted tables
when the common frozen word has no radius-seven table. -/
theorem uniform_fit_without_nearby {F Row : Type} [Field F] {width : ℕ}
    (domain : Position ↪ F) (known : Finset Position) (raw : Position → Row → Fin width → F)
    (noNearby : ResponseCoefficients.nearbySource (m := 8) domain known raw 7 = none) [SampleableType Draw] :
    Pr{let first ← $ᵗ Draw
       let second ← $ᵗ Draw}[
      ∃ left right : Row → Fin 8 → Fin width → F,
        (∀ i row, BlockEncoder.encode domain (left row) (first i) = raw (first i) row) ∧
        (∀ i row, BlockEncoder.encode domain (right row) (second i) = raw (second i) row)] ≤
      (1 : ENNReal)/2^135 + (1 : ENNReal)/2^82 := by
  let sampler : ProbComp (Draw × Draw) := do
    let first ← $ᵗ Draw
    let second ← $ᵗ Draw
    pure (first, second)
  let fits (pair : Draw × Draw) :=
    ∃ left right : Row → Fin 8 → Fin width → F,
      (∀ i row, BlockEncoder.encode domain (left row) (pair.1 i) = raw (pair.1 i) row) ∧
      (∀ i row, BlockEncoder.encode domain (right row) (pair.2 i) = raw (pair.2 i) row)
  let small (pair : Draw × Draw) := (Finset.univ.image pair.1 ∩ Finset.univ.image pair.2).card < 8
  let miss (pair : Draw × Draw) := MissesEight pair.1 pair.2
  have included := prEvent_mono sampler fits (fun pair => small pair ∨ miss pair) (by
    intro pair hit
    obtain ⟨left, right, firstFit, secondFit⟩ := hit
    by_cases few : small pair
    · exact Or.inl few
    · exact Or.inr (misses_eight domain known raw left right pair.1 pair.2 firstFit secondFit (Nat.le_of_not_gt few) noNearby))
  have rates := add_le_add BalancedTwoOpeningColumns.final_shared_draws_coverage uniform_misses_eight
  simpa only [sampler, fits, small, miss, prEvent_norm] using (included.trans
    ((prEvent_or_le sampler small miss).trans (by simpa only [sampler, small, miss, prEvent_norm] using rates)))


private theorem support_product_le (left right : ℕ) (total : left + right ≤ 39) :
    left * right ≤ 380 := by
  have product : (left : ℤ) * (right : ℤ) ≤ 380 := by
    have totalInt : (left : ℤ) + (right : ℤ) ≤ 39 := by exact_mod_cast total
    have bound : (left : ℤ) * (right : ℤ) ≤ (left : ℤ) * (39 - left) :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    have interval : 0 ≤ ((left : ℤ) - 19) * ((left : ℤ) - 20) := by
      by_cases small : left ≤ 19
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    nlinarith
  exact_mod_cast product

theorem confined_pair_rate (left right : ℕ) (total : left + right ≤ 39) :
    (((left : ENNReal)/32)^128 * ((right : ENNReal)/32)^128) ≤ (1 : ENNReal)/2^183 := by
  have rational : (((left : NNReal)/32)^128 * ((right : NNReal)/32)^128) ≤ 1/2^183 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [← mul_pow, div_mul_div_comm]
    have product : (left : ℝ) * (right : ℝ) ≤ 380 := by exact_mod_cast support_product_le left right total
    calc
      _ ≤ ((380 : ℝ)/(32 * 32))^128 := by gcongr
      _ ≤ _ := by norm_num
  simpa only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_natCast,
    ENNReal.coe_div (by norm_num : (32 : NNReal) ≠ 0),
    ENNReal.coe_div (by positivity : (2 : NNReal)^183 ≠ 0),
    ENNReal.coe_one, ENNReal.coe_ofNat] using ENNReal.coe_le_coe.mpr rational

/-- Condition on the first ordered draw. Each later trial may select its
support using that draw. A bound on the number of trials is an explicit
hypothesis of the experiment, independent of the per-trial marginal law. -/
theorem bounded_continuations {R : Type} [Fintype R]
    (firstSupport : Finset Position)
    (continuation : Draw → ProbComp (R → Finset Position × Draw))
    (marginal : ∀ first trial,
      Pr{let tries ← continuation first}[
        firstSupport.card + (tries trial).1.card ≤ 39 ∧ ∀ i, (tries trial).2 i ∈ (tries trial).1] ≤
      (((39 - firstSupport.card : ℕ) : ENNReal)/32)^128) :
    let next (first : Draw) : ProbComp (Draw × (R → Finset Position × Draw)) := do
      let tries ← continuation first
      pure (first, tries)
    Pr{let result ← ($ᵗ Draw).bind next}[
      (∀ i, result.1 i ∈ firstSupport) ∧
      ∃ trial, firstSupport.card + (result.2 trial).1.card ≤ 39 ∧
        ∀ i, (result.2 trial).2 i ∈ (result.2 trial).1] ≤
      (Fintype.card R : ENNReal) * ((1 : ENNReal)/2^183) := by
  dsimp only
  let next (first : Draw) : ProbComp (Draw × (R → Finset Position × Draw)) := do
    let tries ← continuation first
    pure (first, tries)
  let fits (first : Draw) := ∀ i, first i ∈ firstSupport
  let succeeds (result : Draw × (R → Finset Position × Draw)) :=
    fits result.1 ∧ ∃ trial, firstSupport.card + (result.2 trial).1.card ≤ 39 ∧
      ∀ i, (result.2 trial).2 i ∈ (result.2 trial).1
  have bound := prEvent_bind_le_prEvent_mul_of_forall_le ($ᵗ Draw) next fits succeeds
    (fun first yes => by
      simpa only [next, succeeds, yes, true_and, prEvent_norm] using
        prEvent_exists_le_card_mul (continuation first) _ (marginal first))
    (fun first no => by
      simp only [next, succeeds, no, false_and, prEvent_norm]
      exact prEvent_eq_zero_of_forall_not _ _ (fun _ => id))
  unfold fits at bound
  rw [ColumnOpening.probability_all_draws_in, Fintype.card_fin] at bound
  have firstSize : firstSupport.card ≤ 32 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have total : firstSupport.card + (39 - firstSupport.card) ≤ 39 := by omega
  refine bound.trans ?_
  calc
    _ = (Fintype.card R : ENNReal) *
        ((((firstSupport.card : ENNReal)/32)^128) * ((((39 - firstSupport.card : ℕ) : ENNReal)/32)^128)) := by ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl (confined_pair_rate _ _ total)

theorem continuation_margin (trials : ℕ) (bounded : trials ≤ 2^54) :
    (trials : ENNReal) * ((1 : ENNReal)/2^183) ≤ (1 : ENNReal)/2^129 := by
  have rational : (trials : NNReal) * (1/2^183) ≤ 1/2^129 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    have cap : (trials : ℝ) ≤ 2^54 := by exact_mod_cast bounded
    calc
      _ ≤ (2 : ℝ)^54 * (1/2^183) := mul_le_mul_of_nonneg_right cap (by positivity)
      _ ≤ _ := by norm_num
  simpa only [ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_div (by positivity : (2 : NNReal)^183 ≠ 0),
    ENNReal.coe_div (by positivity : (2 : NNReal)^129 ≠ 0),
    ENNReal.coe_pow, ENNReal.coe_one, ENNReal.coe_ofNat] using ENNReal.coe_le_coe.mpr rational

end
end FormalProof4FHE.HasteBoots.FinalSourceNoNearbyPair
