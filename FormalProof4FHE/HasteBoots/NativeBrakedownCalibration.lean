module
public import FormalProof4FHE.HasteBoots.RectangularPCSParameters
public import FormalProof4FHE.HasteBoots.ResponseCoefficients
public import FormalProof4FHE.HasteBoots.NativeGoldBlockCode
public import FormalProof4FHE.HasteBoots.NativeFields
@[expose] public section

/-! Exact candidate arithmetic for original-size protocol-12/schedule-5
Brakedown roles with helper-basis tests. Quotas remain configurable: the
certificates below require at least 544 ordered draws. This is not an
implementation-refinement or whole-PBS expected-work theorem. -/
namespace FormalProof4FHE.HasteBoots.NativeBrakedownCalibration
open RectangularPCSParameters (finiteProximity finiteColumns finiteError)
open PCSParameters (distance)
noncomputable section

inductive Field where | goldilocks | babyBear
  deriving DecidableEq
inductive Role where | source | helper | finalSource | finalHelper
  deriving DecidableEq

def polynomialSize : ℕ := 1024
def lweDimension : ℕ := 728

def prime : Field → ℕ
  | .goldilocks => NativeFields.goldilocksModulus
  | .babyBear => NativeFields.babyBearModulus

def codeWidth : Field → ℕ | .goldilocks => 4 | .babyBear => 8

def testWidth (field : Field) : Role → ℕ
  | .source | .finalSource => codeWidth field
  | .helper | .finalHelper => match field with | .goldilocks => 3 | .babyBear => 6

def roleVariables (field : Field) (role : Role) : ℕ :=
  let short := NativeGoldBlockCode.nextLog (2*polynomialSize/codeWidth field)
  let rounds := NativeGoldBlockCode.nextLog lweDimension
  let lanes := NativeGoldBlockCode.nextLog (codeWidth field)
  match role with
  | .source => short+rounds
  | .helper => short+rounds+lanes
  | .finalSource => short
  | .finalHelper => short+lanes

def left (field : Field) (role : Role) : ℕ := roleVariables field role / 2

def message (field : Field) (role : Role) : ℕ :=
  NativeGoldBlockCode.paddedBlocks (2^(roleVariables field role-left field role)) (codeWidth field)

def domain (field : Field) (role : Role) : ℕ :=
  NativeGoldBlockCode.domainBlocks (2^(roleVariables field role-left field role)) (codeWidth field) 2

def height (field : Field) (role : Role) : ℕ := (domain field role).size-1

def radius (field : Field) (role : Role) : ℕ := (distance (height field role) (message field role)-1)/3

def proximity (field : Field) (role : Role) : NNReal :=
  finiteProximity (prime field) (testWidth field role) (height field role) (message field role)

def columns (field : Field) (role : Role) (queries : ℕ) : NNReal :=
  finiteColumns (height field role) (message field role) queries (radius field role)

def error (field : Field) (role : Role) (queries : ℕ) : NNReal := proximity field role + columns field role queries

def dimensions : Field → Role → ℕ × ℕ × ℕ
  | .goldilocks,.source => (9,256,4)
  | .goldilocks,.helper => (10,512,3)
  | .goldilocks,.finalSource => (5,8,4)
  | .goldilocks,.finalHelper => (5,16,3)
  | .babyBear,.source => (7,64,8)
  | .babyBear,.helper => (9,256,6)
  | .babyBear,.finalSource => (5,2,8)
  | .babyBear,.finalHelper => (5,8,6)

theorem geometry (field : Field) (role : Role) :
    (height field role,message field role,testWidth field role) = dimensions field role := by
  cases field <;> cases role <;> decide +kernel

theorem height_eq (field : Field) (role : Role) : height field role = (dimensions field role).1 :=
  congrArg Prod.fst (geometry field role)
theorem message_eq (field : Field) (role : Role) : message field role = (dimensions field role).2.1 :=
  congrArg (fun value => value.2.1) (geometry field role)
theorem testWidth_eq (field : Field) (role : Role) : testWidth field role = (dimensions field role).2.2 :=
  congrArg (fun value => value.2.2) (geometry field role)

theorem domains (field : Field) (role : Role) : 2^(height field role) = domain field role := by
  cases field <;> cases role <;> decide +kernel

theorem radius_valid (field : Field) (role : Role) :
    radius field role < prime field ∧ 3*radius field role < distance (height field role) (message field role) := by
  cases field <;> cases role <;> decide +kernel

theorem column_ratios (field : Field) (role : Role) :
    (((2^(height field role)-(distance (height field role) (message field role)-radius field role) : ℕ) : NNReal)/(2^(height field role) : ℕ)) ≤ 5/6 ∧
    (((2^(height field role)-(radius field role+1) : ℕ) : NNReal)/(2^(height field role) : ℕ)) ≤ 5/6 := by
  cases field <;> cases role <;> constructor <;> rw [← NNReal.coe_le_coe] <;>
    norm_num [radius,height_eq,message_eq,dimensions,distance]

theorem proximity_gold (role : Role) : proximity .goldilocks role ≤ 1/2^164 := by
  cases role <;> rw [← NNReal.coe_le_coe] <;>
    norm_num [proximity,finiteProximity,prime,NativeFields.goldilocksModulus,testWidth_eq,height_eq,message_eq,dimensions,distance]

/-- At the native BabyBear widths the projective union for up to two
helper error patterns or four source error patterns fits a 154-bit charge. -/
theorem babyBear_low_rank_field_charge (role : Role) (rank : ℕ)
    (small : rank ≤ testWidth .babyBear role - 4) :
    ((∑ j ∈ Finset.range rank, NativeFields.babyBearModulus ^ j : ℕ) : ENNReal) *
      ((1 : ENNReal) / NativeFields.babyBearModulus)^testWidth .babyBear role ≤ 1 / (2 : ENNReal)^154 := by
  have grow := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono small)
    (f := fun j => NativeFields.babyBearModulus ^ j) (fun _ _ _ => Nat.zero_le _)
  apply (mul_le_mul' (Nat.cast_le.mpr grow) le_rfl).trans
  have numeric : ((∑ j ∈ Finset.range (testWidth .babyBear role - 4), NativeFields.babyBearModulus ^ j : ℕ) : NNReal) *
      ((1 : NNReal) / NativeFields.babyBearModulus)^testWidth .babyBear role ≤ 1 / (2 : NNReal)^154 := by
    cases role <;> rw [← NNReal.coe_le_coe] <;>
      norm_num [testWidth, codeWidth, NativeFields.babyBearModulus, Finset.sum_range_succ]
  simpa only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_div (by norm_num [NativeFields.babyBearModulus] : (NativeFields.babyBearModulus : NNReal) ≠ 0),
    ENNReal.coe_div (by positivity : (2 : NNReal)^154 ≠ 0), ENNReal.coe_ofNat,
    ENNReal.coe_one, ENNReal.coe_natCast] using ENNReal.coe_le_coe.mpr numeric

/-- Count ordered native final-role draws. Small supports are covered by
all (m-1)-subsets; larger alternatives are counted by their interpolation subsets. -/
def alternativeDrawCount (m referenceColumns excess : ℕ) : ℕ :=
  Nat.choose 32 (m-1) * (m-1)^128 + ∑ d ∈ Finset.range (excess+1),
    ((Nat.choose 32 m - referenceColumns.choose m) / (m+d).choose m) * (m+d)^128

theorem babyBear_final_alternative_draw_counts :
    alternativeDrawCount 2 22 9 * 2^195 ≤ 32^128 ∧
    alternativeDrawCount 8 24 7 * 2^129 ≤ 32^128 := by
  norm_num [alternativeDrawCount, Finset.sum_range_succ, Nat.choose_eq_factorial_div_factorial, Nat.factorial_succ]

open scoped Classical in
/-- Count pairs of ordered 128-draw sequences confined to distinct final-helper
tables on the same frozen word. Either draw confined to seven columns is counted
separately, allowing any number of tables with fewer than eight agreements. -/
theorem final_helper_distinct_pair_draw_count {Row : Type} {b : ℕ}
    (domain : Fin 32 ↪ NativeFields.BabyBear) (raw : Fin 32 → Row → Fin b → NativeFields.BabyBear)
    (family : Finset (Row → Fin 8 → Fin b → NativeFields.BabyBear))
    (agrees : (Row → Fin 8 → Fin b → NativeFields.BabyBear) → Finset (Fin 32))
    (large : ∀ t ∈ family, 8 ≤ (agrees t).card)
    (fits : ∀ t ∈ family, ∀ p ∈ agrees t, ∀ r, BlockEncoder.encode domain (t r) p = raw p r) :
    (2 * (Nat.choose 32 7 * 7^128) * 32^128 +
      ∑ x ∈ family, ∑ y ∈ family, if x = y then 0 else
        (agrees x).card ^ 128 * (agrees y).card ^ 128) * 2^136 ≤ (32^128)^2 := by
  classical
  have count : family.card ≤ Nat.choose 32 8 := by
    have pack := ResponseCoefficients.candidate_agreement_packing domain Finset.univ raw family agrees
      (fun t _ => Finset.subset_univ _) fits
    have occupied : (∑ _ ∈ family, 1) ≤ ∑ t ∈ family, (agrees t).card.choose 8 :=
      Finset.sum_le_sum fun t ht => Nat.choose_pos (large t ht)
    simpa using occupied.trans pack
  have cap (a c : ℕ) (total : a + c < 40) : a * c ≤ 380 := by
    have room : c ≤ 39 - a := by omega
    apply (Nat.mul_le_mul_left a room).trans
    have ar : a ≤ 39 := by omega
    interval_cases a <;> decide
  have pair x (hx : x ∈ family) y (hy : y ∈ family) :
      (if x = y then 0 else (agrees x).card ^ 128 * (agrees y).card ^ 128) ≤ 380^128 := by
    split
    · exact Nat.zero_le _
    · rename_i different
      have room := ResponseCoefficients.agreement_card_lt_of_distinct domain Finset.univ
        (agrees x) (agrees y) raw x y different (Finset.subset_univ _) (Finset.subset_univ _) (fits x hx) (fits y hy)
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (cap _ _ (by simpa using room)) _
  have bound := Finset.sum_le_sum fun x hx => Finset.sum_le_sum (pair x hx)
  simp only [Finset.sum_const, nsmul_eq_mul] at bound
  have total := bound.trans (Nat.mul_le_mul count (Nat.mul_le_mul_right _ count))
  apply (Nat.mul_le_mul_right _ (Nat.add_le_add_left total _)).trans
  decide +kernel

set_option maxHeartbeats 1200000 in
open OracleSpec OracleComp ProbabilityTheory in
open scoped Classical in
/-- The unique 15-column table contributes only one confinement probability;
the other alternative tables fit at most 14 columns. -/
theorem final_helper_alternative_probability {Row : Type} [Fintype Row] {b : ℕ}
    (domain : Fin 32 ↪ NativeFields.BabyBear) (raw : Fin 32 → Row → Fin b → NativeFields.BabyBear)
    (reference : Row → Fin 8 → Fin b → NativeFields.BabyBear)
    (close : 24 ≤ (Finset.univ.filter (fun p => ∀ r, BlockEncoder.encode domain (reference r) p = raw p r)).card) :
    Pr{let draw ← $ᵗ (Fin 128 → Fin 32)}[∃ t : Row → Fin 8 → Fin b → NativeFields.BabyBear,
      t ≠ reference ∧ ∀ j r, BlockEncoder.encode domain (t r) (draw j) = raw (draw j) r] ≤ 1 / (2 : ENNReal)^139 := by
  classical
  let agrees := fun (t : Row → Fin 8 → Fin b → NativeFields.BabyBear) => Finset.univ.filter fun p =>
    ∀ r, BlockEncoder.encode domain (t r) p = raw p r
  let alternatives := Finset.univ.erase reference
  let light := alternatives.filter fun t => (agrees t).card ≤ 14
  let peak := alternatives.filter fun t => 15 ≤ (agrees t).card
  have fits t p (hp : p ∈ agrees t) := (Finset.mem_filter.mp hp).2
  have distinct t (hp : t ∈ alternatives) := (Finset.mem_erase.mp hp).1
  have refSize : 24 ≤ (agrees reference).card := by
    apply close.trans_eq
    apply congrArg Finset.card
    ext p
    simp only [agrees, Finset.mem_filter, Finset.mem_univ, true_and]
  have peakData (t) (ht : t ∈ peak) : t ≠ reference ∧ 15 ≤ (agrees t).card := by
    obtain ⟨member, large⟩ := Finset.mem_filter.mp ht
    exact ⟨distinct _ member, large⟩
  have size : peak.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    exact ResponseCoefficients.unique_final_helper_peak domain raw reference agrees fits refSize x y
      (peakData x hx).1 (peakData y hy).1 (peakData x hx).2 (peakData y hy).2
  let hits := fun (family : Finset (Row → Fin 8 → Fin b → NativeFields.BabyBear)) (draw : Fin 128 → Fin 32) => ∃ t ∈ family, ∀ j, draw j ∈ agrees t
  let sample := ($ᵗ (Fin 128 → Fin 32) : ProbComp _)
  have low := ResponseCoefficients.alternative_draw_probability_le domain Finset.univ raw reference light
    (fun h => (distinct _ (Finset.mem_filter.mp h).1) rfl) agrees (fun _ _ => Finset.subset_univ _)
    (fun t _ => fits t) 6 128 (by decide) (fun t ht => (Finset.mem_filter.mp ht).2)
  have high : Pr{let draw ← sample}[hits peak draw] ≤ ((15 : ENNReal) / 32)^128 := by
    apply (prEvent_exists_finset_le_card_mul peak sample (fun t draw => ∀ j, draw j ∈ agrees t)
      (ε := ((15 : ENNReal) / 32)^128) ?_).trans
    · simpa only [Nat.cast_one, one_mul] using mul_le_mul' (Nat.cast_le.mpr size : (peak.card : ENNReal) ≤ (1 : ℕ)) (le_refl (((15 : ENNReal) / 32)^128))
    · intro t ht
      have bound := ResponseCoefficients.agreement_card_lt_of_distinct domain Finset.univ (agrees t) (agrees reference)
        raw t reference (distinct _ (Finset.mem_filter.mp ht).1) (Finset.subset_univ _) (Finset.subset_univ _) (fits _) (fits _)
      simp only [Finset.card_univ, Fintype.card_fin] at bound
      rw [ColumnOpening.probability_all_draws_in, Fintype.card_fin]
      exact pow_le_pow_left' (ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega : (agrees t).card ≤ 15)) _) _
  apply (prEvent_mono sample _ (fun draw => hits light draw ∨ hits peak draw) ?_).trans
  · apply (prEvent_or_le sample (hits light) (hits peak)).trans
    refine (add_le_add low high).trans ?_
    simp only [Finset.card_univ, Fintype.card_fin]
    let weight := fun d : ℕ => (((32 : ℕ).choose 8 - (24 : ℕ).choose 8) / (8+d).choose 8 : ℕ)
    have replaceSum : (∑ d ∈ Finset.range 7, ((((32 : ℕ).choose 8 - (agrees reference).card.choose 8) / (8+d).choose 8 : ℕ) : ENNReal) *
        (((8+d : ℕ) : ENNReal) / 32)^128) ≤
        ∑ d ∈ Finset.range 7, (weight d : ENNReal) * (((8+d : ℕ) : ENNReal) / 32)^128 := by
      apply Finset.sum_le_sum
      intro d _
      exact mul_le_mul' (Nat.cast_le.mpr (Nat.div_le_div_right (Nat.sub_le_sub_left (Nat.choose_le_choose 8 refSize) _))) le_rfl
    apply (add_le_add (add_le_add le_rfl replaceSum) le_rfl).trans
    have numeric : (((32 : ℕ).choose 7 : ℕ) : NNReal) * ((7 : NNReal) / 32)^128 +
        (∑ d ∈ Finset.range 7, (weight d : NNReal) * (((8+d : ℕ) : NNReal) / 32)^128) +
        ((15 : NNReal) / 32)^128 ≤ 1 / (2 : NNReal)^139 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      rw [← NNReal.coe_le_coe]
      norm_num [weight, Finset.sum_range_succ, Nat.choose_eq_factorial_div_factorial, Nat.factorial_succ]
    simpa only [ENNReal.coe_add, ENNReal.ofNNReal_finsetSum, ENNReal.coe_mul, ENNReal.coe_pow,
      ENNReal.coe_div (by norm_num : (32 : NNReal) ≠ 0), ENNReal.coe_div (by positivity : (2 : NNReal)^139 ≠ 0),
      ENNReal.coe_natCast, ENNReal.coe_one, ENNReal.coe_ofNat, Nat.reduceSub, Nat.cast_ofNat] using ENNReal.coe_le_coe.mpr numeric
  · rintro draw ⟨t, diff, valid⟩
    have member : t ∈ alternatives := Finset.mem_erase.mpr ⟨diff, Finset.mem_univ _⟩
    have allFit j : draw j ∈ agrees t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, valid j⟩
    by_cases small : (agrees t).card ≤ 14
    · exact Or.inl ⟨t, Finset.mem_filter.mpr ⟨member, small⟩, allFit⟩
    · exact Or.inr ⟨t, Finset.mem_filter.mpr ⟨member, by omega⟩, allFit⟩

set_option maxHeartbeats 1200000 in
open OracleSpec OracleComp ProbabilityTheory in
open scoped Classical in
/-- Above fourteen agreements, each alternative interpolates on the complement
of the reference agreements. At most one alternative can attain seventeen. -/
theorem final_helper_22_alternative_probability {Row : Type} [Fintype Row] {b : ℕ}
    (domain : Fin 32 ↪ NativeFields.BabyBear) (raw : Fin 32 → Row → Fin b → NativeFields.BabyBear)
    (reference : Row → Fin 8 → Fin b → NativeFields.BabyBear)
    (close : 22 ≤ (Finset.univ.filter (fun p => ∀ r, BlockEncoder.encode domain (reference r) p = raw p r)).card) :
    Pr{let draw ← $ᵗ (Fin 128 → Fin 32)}[∃ t : Row → Fin 8 → Fin b → NativeFields.BabyBear,
      t ≠ reference ∧ ∀ j r, BlockEncoder.encode domain (t r) (draw j) = raw (draw j) r] ≤ 1 / (2 : ENNReal)^116 := by
  classical
  let agrees := fun (t : Row → Fin 8 → Fin b → NativeFields.BabyBear) => Finset.univ.filter fun p =>
    ∀ r, BlockEncoder.encode domain (t r) p = raw p r
  let alternatives := Finset.univ.erase reference
  let light := alternatives.filter fun t => (agrees t).card ≤ 14
  let middle := alternatives.filter fun t => 15 ≤ (agrees t).card ∧ (agrees t).card ≤ 16
  let peak := alternatives.filter fun t => 17 ≤ (agrees t).card
  have fits t p (hp : p ∈ agrees t) := (Finset.mem_filter.mp hp).2
  have distinct t (hp : t ∈ alternatives) := (Finset.mem_erase.mp hp).1
  have refSize : 22 ≤ (agrees reference).card := by
    apply close.trans_eq
    apply congrArg Finset.card
    ext p
    simp only [agrees, Finset.mem_filter, Finset.mem_univ, true_and]
  let errors := Finset.univ \ agrees reference
  have errorsBound : errors.card ≤ 10 := by
    unfold errors
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have outside (t) (different : t ≠ reference) :
      (agrees t).card ≤ ((agrees t) \ agrees reference).card + 7 := by
    have shared : ((agrees t) ∩ agrees reference).card < 8 := by
      by_contra! many
      obtain ⟨basis, sub, size⟩ := Finset.exists_subset_card_eq many
      exact different ((ResponseCoefficients.existsUnique_source_on_columns domain basis raw size).unique
        (fun p hp => fits t p (Finset.mem_inter.mp (sub hp)).1)
        (fun p hp => fits reference p (Finset.mem_inter.mp (sub hp)).2))
    have total := Finset.card_sdiff_add_card_inter (agrees t) (agrees reference)
    omega
  have countBand (family : Finset _) (n : ℕ)
      (lower : ∀ t ∈ family, t ≠ reference ∧ n + 7 ≤ (agrees t).card) :
      family.card * n.choose 8 ≤ (10 : ℕ).choose 8 := by
    let off := fun t => agrees t \ agrees reference
    have packed := ResponseCoefficients.candidate_agreement_packing domain errors raw family off
      (fun _ _ => Finset.sdiff_subset_sdiff_left _ (Finset.subset_univ _))
      (fun t _ p hp => fits t p (Finset.mem_sdiff.mp hp).1)
    have lo := Finset.sum_le_sum (s := family) (fun t ht => Nat.choose_le_choose 8
      (show n ≤ (off t).card by
        obtain ⟨diff, many⟩ := lower t ht
        have bound := outside t diff
        unfold off
        omega))
    simp only [Finset.sum_const, nsmul_eq_mul] at lo
    exact (lo.trans packed).trans (Nat.choose_le_choose 8 errorsBound)
  have midSize : middle.card ≤ 45 := by
    have bound := countBand middle 8 (fun t ht =>
      ⟨distinct _ (Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2.1⟩)
    norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial_succ] at bound
    exact bound
  have peakSize : peak.card ≤ 1 := by
    have bound := countBand peak 10 (fun t ht =>
      ⟨distinct _ (Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2⟩)
    norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial_succ] at bound
    omega
  let hits := fun (family : Finset (Row → Fin 8 → Fin b → NativeFields.BabyBear)) (draw : Fin 128 → Fin 32) => ∃ t ∈ family, ∀ j, draw j ∈ agrees t
  let sample := ($ᵗ (Fin 128 → Fin 32) : ProbComp _)
  have low := ResponseCoefficients.alternative_draw_probability_le domain Finset.univ raw reference light
    (fun h => (distinct _ (Finset.mem_filter.mp h).1) rfl) agrees (fun _ _ => Finset.subset_univ _)
    (fun t _ => fits t) 6 128 (by decide) (fun t ht => (Finset.mem_filter.mp ht).2)
  have band (family : Finset _) (cap : ℕ) (limit : ∀ t ∈ family, (agrees t).card ≤ cap) :
      Pr{let draw ← sample}[hits family draw] ≤ family.card * ((cap : ENNReal) / 32)^128 := by
    apply prEvent_exists_finset_le_card_mul family sample (fun t draw => ∀ j, draw j ∈ agrees t)
    intro t ht
    rw [ColumnOpening.probability_all_draws_in, Fintype.card_fin]
    exact pow_le_pow_left' (ENNReal.div_le_div_right (Nat.cast_le.mpr (limit t ht)) _) _
  have mid := (band middle 16 (fun t ht => (Finset.mem_filter.mp ht).2.2)).trans
    (mul_le_mul' (Nat.cast_le.mpr midSize) le_rfl)
  have top := (band peak 17 (fun t ht => by
    have bound := ResponseCoefficients.agreement_card_lt_of_distinct domain Finset.univ (agrees t) (agrees reference)
      raw t reference (distinct _ (Finset.mem_filter.mp ht).1) (Finset.subset_univ _) (Finset.subset_univ _) (fits _) (fits _)
    simp only [Finset.card_univ, Fintype.card_fin] at bound
    omega)).trans (mul_le_mul' (Nat.cast_le.mpr peakSize) le_rfl)
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at top mid
  apply (prEvent_mono sample _ (fun draw => hits light draw ∨ hits middle draw ∨ hits peak draw) ?_).trans
  · apply (prEvent_or_le sample (hits light) (fun draw => hits middle draw ∨ hits peak draw)).trans
    refine (add_le_add low ((prEvent_or_le sample (hits middle) (hits peak)).trans (add_le_add mid top))).trans ?_
    simp only [Finset.card_univ, Fintype.card_fin]
    let weight := fun d : ℕ => (((32 : ℕ).choose 8 - (22 : ℕ).choose 8) / (8+d).choose 8 : ℕ)
    have replaceSum : (∑ d ∈ Finset.range 7, ((((32 : ℕ).choose 8 - (agrees reference).card.choose 8) / (8+d).choose 8 : ℕ) : ENNReal) *
        (((8+d : ℕ) : ENNReal) / 32)^128) ≤
        ∑ d ∈ Finset.range 7, (weight d : ENNReal) * (((8+d : ℕ) : ENNReal) / 32)^128 := by
      apply Finset.sum_le_sum
      intro d _
      exact mul_le_mul' (Nat.cast_le.mpr (Nat.div_le_div_right (Nat.sub_le_sub_left (Nat.choose_le_choose 8 refSize) _))) le_rfl
    apply (add_le_add (add_le_add le_rfl replaceSum) le_rfl).trans
    have numeric : (((32 : ℕ).choose 7 : ℕ) : NNReal) * ((7 : NNReal) / 32)^128 +
        (∑ d ∈ Finset.range 7, (weight d : NNReal) * (((8+d : ℕ) : NNReal) / 32)^128) +
        (45 * ((16 : NNReal) / 32)^128 + ((17 : NNReal) / 32)^128) ≤ 1 / (2 : NNReal)^116 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      rw [← NNReal.coe_le_coe]
      norm_num [weight, Finset.sum_range_succ, Nat.choose_eq_factorial_div_factorial, Nat.factorial_succ]
    simpa only [ENNReal.coe_add, ENNReal.ofNNReal_finsetSum, ENNReal.coe_mul, ENNReal.coe_pow,
      ENNReal.coe_div (by norm_num : (32 : NNReal) ≠ 0), ENNReal.coe_div (by positivity : (2 : NNReal)^116 ≠ 0),
      ENNReal.coe_natCast, ENNReal.coe_one, ENNReal.coe_ofNat, Nat.reduceSub, Nat.cast_ofNat] using ENNReal.coe_le_coe.mpr numeric
  · rintro draw ⟨t, diff, valid⟩
    have member : t ∈ alternatives := Finset.mem_erase.mpr ⟨diff, Finset.mem_univ _⟩
    have allFit j : draw j ∈ agrees t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, valid j⟩
    by_cases small : (agrees t).card ≤ 14
    · exact Or.inl ⟨t, Finset.mem_filter.mpr ⟨member, small⟩, allFit⟩
    · by_cases capped : (agrees t).card ≤ 16
      · exact Or.inr (Or.inl ⟨t, Finset.mem_filter.mpr ⟨member, by omega, capped⟩, allFit⟩)
      · exact Or.inr (Or.inr ⟨t, Finset.mem_filter.mpr ⟨member, by omega⟩, allFit⟩)

open ProbabilityTheory in
open scoped Classical in
theorem babyBear_final_alternative_probability {Row : Type} [Fintype Row] {b m : ℕ}
    (domain : Fin 32 ↪ NativeFields.BabyBear) (raw : Fin 32 → Row → Fin b → NativeFields.BabyBear)
    (reference : Row → Fin m → Fin b → NativeFields.BabyBear) (a bits : ℕ)
    (configuration : (m = 2 ∧ a = 22 ∧ bits = 195) ∨ (m = 8 ∧ a = 24 ∧ bits = 129))
    (close : a ≤ (Finset.univ.filter (fun p => ∀ r, BlockEncoder.encode domain (reference r) p = raw p r)).card) :
    Pr{let draw ← $ᵗ (Fin 128 → Fin 32)}[∃ t : Row → Fin m → Fin b → NativeFields.BabyBear,
      t ≠ reference ∧ ∀ j r, BlockEncoder.encode domain (t r) (draw j) = raw (draw j) r] ≤
      1 / (2 : ENNReal)^bits := by
  classical
  have numerical : alternativeDrawCount m a (32-a-1) * 2^bits ≤ 32^128 := by
    rcases configuration with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact babyBear_final_alternative_draw_counts.1
    · exact babyBear_final_alternative_draw_counts.2
  have capacity : m-1 ≤ 32 := by rcases configuration with h | h <;> omega
  have room : 32 ≤ a + (32-a-1) + 1 := by omega
  have packed := ResponseCoefficients.any_alternative_draw_probability_le domain raw reference Finset.univ a
    (32-a-1) 128 (by simpa using capacity) (by simpa using room) (by
      convert close using 1
      congr 1
      ext p
      simp)
  simp only [Finset.card_univ, Fintype.card_fin, Finset.mem_univ, true_and] at packed
  exact packed.trans (ResponseCoefficients.alternative_count_probability_le 32 m a (32-a-1) 128 bits
    (by decide) numerical)

theorem proximity_babyBear (role : Role) : proximity .babyBear role ≤ 1/2^137 := by
  cases role <;> rw [← NNReal.coe_le_coe] <;>
    norm_num [proximity,finiteProximity,prime,NativeFields.babyBearModulus,testWidth_eq,height_eq,message_eq,dimensions,distance]

theorem fiveSixths_544 : (5/6 : NNReal)^544 ≤ 1/2^141 := by
  have block : (5/6 : NNReal)^27 ≤ 1/2^7 := by rw [← NNReal.coe_le_coe]; norm_num
  have tail : (5/6 : NNReal)^4 ≤ 1/2 := by rw [← NNReal.coe_le_coe]; norm_num
  calc
    _ = ((5/6 : NNReal)^27)^20 * (5/6 : NNReal)^4 := by rw [← pow_mul,← pow_add]
    _ ≤ (1/2^7 : NNReal)^20 * (1/2 : NNReal) := mul_le_mul' (pow_le_pow_left' block 20) tail
    _ = _ := by norm_num

theorem columns_le (field : Field) (role : Role) (queries : ℕ) (enough : 544 ≤ queries) :
    columns field role queries ≤ 1/2^141 := by
  obtain ⟨near,far⟩ := column_ratios field role
  have base : (5/6 : NNReal) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
  apply le_trans _ fiveSixths_544
  apply le_trans _ (pow_le_pow_right_of_le_one' base enough)
  exact max_le (pow_le_pow_left' near queries) (pow_le_pow_left' far queries)
theorem prime_nonzero (field : Field) : prime field ≠ 0 := by cases field <;> decide +kernel

theorem error_le (field : Field) (role : Role) (queries : ℕ) (enough : 544 ≤ queries) :
    error field role queries ≤ 17/2^141 := by
  have fieldBound : proximity field role ≤ 1/2^137 := by
    cases field with
    | babyBear => exact proximity_babyBear role
    | goldilocks =>
      apply (proximity_gold role).trans
      rw [← NNReal.coe_le_coe]
      norm_num
  have combined := add_le_add fieldBound (columns_le field role queries enough)
  calc
    _ ≤ (1/2^137 : NNReal)+1/2^141 := combined
    _ = _ := by norm_num

def totalError (field : Field) (queries : ℕ) : NNReal :=
  error field .source queries + error field .helper queries + error field .finalSource queries + error field .finalHelper queries

theorem totalError_le (field : Field) (queries : ℕ) (enough : 544 ≤ queries) :
    totalError field queries ≤ 17/2^139 := by
  have bounded := add_le_add (add_le_add (add_le_add (error_le field .source queries enough) (error_le field .helper queries enough))
    (error_le field .finalSource queries enough)) (error_le field .finalHelper queries enough)
  calc
    _ ≤ (17/2^141 : NNReal)+17/2^141+17/2^141+17/2^141 := bounded
    _ = _ := by norm_num

/-- An arithmetic allowance for all64 native shapes and the four roles.
The finite shape domain is not an attacker trial or lifetime cap. This lemma
does not itself establish how the application consumes that allowance. -/
theorem shape_allowance (field : Field) (queries : ℕ) (enough : 544 ≤ queries) :
    (2 : NNReal)^128 * (64*totalError field queries) ≤ 17/32 := by
  have bounded := mul_le_mul' (le_refl ((2 : NNReal)^128)) (mul_le_mul' (le_refl (64 : NNReal)) (totalError_le field queries enough))
  calc
    _ ≤ (2 : NNReal)^128*(64*(17/2^139)) := bounded
    _ = _ := by norm_num

theorem error_ennreal_le (field : Field) (role : Role) (queries : ℕ) (enough : 544 ≤ queries) :
    RectangularPCSParameters.error (prime field) (testWidth field role) (height field role) (message field role) queries (radius field role) ≤
      (17 : ENNReal)/2^141 := by
  have finite : finiteError (prime field) (testWidth field role) (height field role) (message field role) queries (radius field role) ≤
      (17 : NNReal)/2^141 := error_le field role queries enough
  have cast := ENNReal.coe_le_coe.mpr finite
  rw [RectangularPCSParameters.finiteError_coe _ _ _ _ _ _ (prime_nonzero field)] at cast
  have nonzero : (2 : NNReal)^141 ≠ 0 := by positivity
  simpa only [ENNReal.coe_div nonzero,ENNReal.coe_pow,ENNReal.coe_ofNat] using cast

/-- Distinct trusted quotas for the four native roles are also supported. -/
def roleError (field : Field) (queries : Role → ℕ) : NNReal :=
  error field .source (queries .source) + error field .helper (queries .helper) +
    error field .finalSource (queries .finalSource) + error field .finalHelper (queries .finalHelper)

theorem roleError_le (field : Field) (queries : Role → ℕ) (enough : ∀ role, 544 ≤ queries role) :
    roleError field queries ≤ 17/2^139 := by
  have bounded := add_le_add (add_le_add (add_le_add (error_le field .source _ (enough .source)) (error_le field .helper _ (enough .helper)))
    (error_le field .finalSource _ (enough .finalSource))) (error_le field .finalHelper _ (enough .finalHelper))
  calc
    _ ≤ (17/2^141 : NNReal)+17/2^141+17/2^141+17/2^141 := bounded
    _ = _ := by norm_num

theorem role_shape_allowance (field : Field) (queries : Role → ℕ) (enough : ∀ role, 544 ≤ queries role) :
    (2 : NNReal)^128 * (64*roleError field queries) ≤ 17/32 := by
  have bounded := mul_le_mul' (le_refl ((2 : NNReal)^128)) (mul_le_mul' (le_refl (64 : NNReal)) (roleError_le field queries enough))
  calc
    _ ≤ (2 : NNReal)^128*(64*(17/2^139)) := bounded
    _ = _ := by norm_num

end
end FormalProof4FHE.HasteBoots.NativeBrakedownCalibration
