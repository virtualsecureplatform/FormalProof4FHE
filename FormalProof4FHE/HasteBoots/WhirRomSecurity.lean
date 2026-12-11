module
public import FormalProof4FHE.HasteBoots.InputIndexedOracle
public import FormalProof4FHE.HasteBoots.WhirParameters
public import FormalProof4FHE.HasteBoots.WhirSoundness
public import FormalProof4FHE.HasteBoots.WhirPbsSoundness
public import FormalProof4FHE.HasteBoots.WhirVcvio
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

namespace FormalProof4FHE.HasteBoots.WhirRomSecurity

open MeasureTheory ProbabilityTheory
open FormalProof4FHE.HasteBoots.InputIndexedOracle
open FormalProof4FHE.HasteBoots.WhirParameters
open FormalProof4FHE.HasteBoots.WhirSoundness
open FormalProof4FHE.HasteBoots.WhirPbsSoundness
open FormalProof4FHE.HasteBoots.WhirVcvio

noncomputable section

/-! ### 1. Exact SHA-512 Collision Probability Directly on `InputIndexedOracle.law` -/

set_option exponentiation.threshold 512 in
/-- Exact pairwise SHA-512 collision probability on the ideal joint ROM `InputIndexedOracle.law`:
    for any two distinct inputs `x ≠ y`, `law {w | sha512 w x = sha512 w y} = (2 ^ 512)⁻¹`. -/
theorem sha512_pair_collision_mass (x y : Input) (hne : x ≠ y) :
    law {w : World | sha512 w x = sha512 w y} = ((2 ^ 512 : ℕ) : ENNReal)⁻¹ := by
  let coords : Bool × Fin 64 → Coordinate := fun p =>
    if p.1 then .inr (x, p.2) else .inr (y, p.2)
  have hinj : Function.Injective coords := by
    intro a b hab
    cases ha : a.1 <;> cases hb : b.1
    · simp only [coords, ha, hb, Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at hab
      exact Prod.ext (ha.trans hb.symm) hab.2
    · simp only [coords, ha, hb, Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at hab
      exact False.elim (hne hab.1.symm)
    · simp only [coords, ha, hb, Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at hab
      exact False.elim (hne hab.1)
    · simp only [coords, ha, hb, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at hab
      exact Prod.ext (ha.trans hb.symm) hab.2
  let evalPair : World → (Bool × Fin 64 → Byte) := fun w p => w (coords p)
  have heval_meas : Measurable evalPair := by
    unfold evalPair
    fun_prop
  let diag : Set (Bool × Fin 64 → Byte) := {f | ∀ i : Fin 64, f (true, i) = f (false, i)}
  have hdiag_meas : MeasurableSet diag := by
    have : diag = ⋂ i : Fin 64, {f : Bool × Fin 64 → Byte | f (true, i) = f (false, i)} := by
      ext f; simp [diag]
    rw [this]
    refine MeasurableSet.iInter fun i => ?_
    exact measurableSet_eq_fun (measurable_pi_apply (true, i)) (measurable_pi_apply (false, i))
  have hpre : {w : World | sha512 w x = sha512 w y} = evalPair ⁻¹' diag := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, diag, evalPair, coords, sha512,
      ↓reduceIte, Bool.false_eq_true, funext_iff]
  rw [hpre, ← Measure.map_apply heval_meas hdiag_meas, finite_coordinates_uniform coords hinj]
  rw [uniformOn, cond_apply MeasurableSet.univ, Set.univ_inter, Measure.count_apply_finite _ (Set.toFinite _),
    Measure.count_apply_finite _ (Set.toFinite _)]
  have hcard_univ : (Set.toFinite (Set.univ : Set (Bool × Fin 64 → Byte))).toFinset.card = 256 ^ 128 := by
    rw [Set.Finite.toFinset_univ, Finset.card_univ, Fintype.card_fun,
      Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
  have hdiag_equiv : diag ≃ (Fin 64 → Byte) :=
    { toFun := fun f i => f.1 (true, i)
      invFun := fun g => ⟨fun p => g p.2, fun i => rfl⟩
      left_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext
        funext ⟨b, i⟩
        cases b
        · exact hf i
        · rfl
      right_inv := fun g => rfl }
  have hcard_diag : (Set.toFinite diag).toFinset.card = 256 ^ 64 := by
    have hnat : Nat.card diag = 256 ^ 64 := by
      rw [Nat.card_congr hdiag_equiv, Nat.card_eq_fintype_card, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin]
    have hmem : ∀ x, x ∈ (Set.toFinite diag).toFinset ↔ x ∈ diag := fun _ => Set.Finite.mem_toFinset _
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    have heq_sub : ((Set.toFinite diag).toFinset : Type) ≃ diag :=
      Equiv.subtypeEquivRight hmem
    rw [Nat.card_congr heq_sub, hnat]
  rw [hcard_diag, hcard_univ]
  have h256_64 : (256 : ℕ) ^ 64 = 2 ^ 512 := by
    have h8 : (256 : ℕ) = 2 ^ 8 := by decide
    rw [h8, ← pow_mul]
  have h256_128 : (256 : ℕ) ^ 128 = 2 ^ 512 * 2 ^ 512 := by
    have h8 : (256 : ℕ) = 2 ^ 8 := by decide
    rw [h8, ← pow_mul, ← pow_add]
  rw [h256_64, h256_128, Nat.cast_mul]
  have hne0 : ((2 ^ 512 : ℕ) : ENNReal) ≠ 0 := by positivity
  have hnetop : ((2 ^ 512 : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.mul_inv (Or.inl hne0) (Or.inl hnetop), mul_assoc,
    ENNReal.inv_mul_cancel hne0 hnetop, mul_one]

set_option exponentiation.threshold 512 in
/-- Union bound over any `Q` queried SHA-512 inputs directly on `InputIndexedOracle.law`:
    the probability that any two distinct inputs collide is at most `Q^2 / 2^512`. -/
theorem sha512_q_query_collision_bound {Q : ℕ} (inputs : Fin Q → Input) :
    law {w : World | ∃ i j : Fin Q, inputs i ≠ inputs j ∧ sha512 w (inputs i) = sha512 w (inputs j)} ≤
      ((Q : ENNReal) ^ 2) / ((2 ^ 512 : ℕ) : ENNReal) := by
  have hsub :
      {w : World | ∃ i j : Fin Q, inputs i ≠ inputs j ∧ sha512 w (inputs i) = sha512 w (inputs j)} ⊆
      ⋃ i : Fin Q, ⋃ j : Fin Q,
        {w : World | inputs i ≠ inputs j ∧ sha512 w (inputs i) = sha512 w (inputs j)} := by
    intro w ⟨i, j, h⟩
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, h⟩⟩
  calc
    law {w : World | ∃ i j : Fin Q, inputs i ≠ inputs j ∧ sha512 w (inputs i) = sha512 w (inputs j)}
        ≤ law (⋃ i : Fin Q, ⋃ j : Fin Q,
            {w : World | inputs i ≠ inputs j ∧ sha512 w (inputs i) = sha512 w (inputs j)}) :=
          measure_mono hsub
    _ ≤ ∑ i : Fin Q, ∑ j : Fin Q,
          law {w : World | inputs i ≠ inputs j ∧ sha512 w (inputs i) = sha512 w (inputs j)} := by
          refine (measure_iUnion_fintype_le law _).trans ?_
          exact Finset.sum_le_sum fun i _ => measure_iUnion_fintype_le law _
    _ ≤ ∑ _i : Fin Q, ∑ _j : Fin Q, ((2 ^ 512 : ℕ) : ENNReal)⁻¹ := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          by_cases hne : inputs i ≠ inputs j
          · have : {w : World | inputs i ≠ inputs j ∧ sha512 w (inputs i) = sha512 w (inputs j)} =
                {w : World | sha512 w (inputs i) = sha512 w (inputs j)} := by
              ext w; simp [hne]
            rw [this, sha512_pair_collision_mass _ _ hne]
          · have : {w : World | inputs i ≠ inputs j ∧ sha512 w (inputs i) = sha512 w (inputs j)} = ∅ := by
              ext w; simp [hne]
            rw [this, measure_empty]
            exact zero_le
    _ = ((Q : ENNReal) ^ 2) / ((2 ^ 512 : ℕ) : ENNReal) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.div_eq_inv_mul, sq]
          ring

/-! ### 2. Direct `MeasureTheory` ROM Work-to-Forge Security for WHIR on `Tape × World` -/

/-- Rational-to-`ENNReal` bridge for nonneg `bcsForgingBound`. -/
lemma ofReal_rat_le_of_le {a b : ℚ} (h : a ≤ b) :
    ENNReal.ofReal (a : ℝ) ≤ ENNReal.ofReal (b : ℝ) :=
  ENNReal.ofReal_le_ofReal (by exact_mod_cast h)

set_option exponentiation.threshold 512 in
/-- Direct `MeasureTheory` ROM reduction on `coins.prod law : Measure (Tape × World)`:
    for any adaptive `Q`-query adversary whose forgery event is covered by a SHA-512
    Merkle collision event (probability `<= Q^2 / 2^512`) and at most `Q` adaptive
    WHIR round-by-round state-flip events (each of probability `<= epsRbr`),
    the actual forgery probability satisfies `(coins.prod law) forged <= bcsForgingBound epsRbr Q`. -/
theorem whir_rom_forging_measure_le {Tape : Type} [MeasurableSpace Tape]
    (coins : Measure Tape)
    (Q : ℕ) (epsRbr : ℚ) (heps_nonneg : 0 ≤ epsRbr)
    (forged collisionEvent : Set (Tape × World))
    (rbrFlipEvent : Fin Q → Set (Tape × World))
    (hcover : forged ⊆ collisionEvent ∪ ⋃ q : Fin Q, rbrFlipEvent q)
    (hcoll : (coins.prod law) collisionEvent ≤ ((Q : ENNReal) ^ 2) / ((2 ^ 512 : ℕ) : ENNReal))
    (hflip : ∀ q : Fin Q, (coins.prod law) (rbrFlipEvent q) ≤ ENNReal.ofReal (epsRbr : ℝ)) :
    (coins.prod law) forged ≤ ENNReal.ofReal (bcsForgingBound epsRbr Q : ℝ) := by
  have h1 : (coins.prod law) forged ≤
      (coins.prod law) collisionEvent + (coins.prod law) (⋃ q : Fin Q, rbrFlipEvent q) :=
    (measure_mono hcover).trans (measure_union_le _ _)
  have h2 : (coins.prod law) (⋃ q : Fin Q, rbrFlipEvent q) ≤
      (Q : ENNReal) * ENNReal.ofReal (epsRbr : ℝ) := by
    calc
      (coins.prod law) (⋃ q : Fin Q, rbrFlipEvent q)
          ≤ ∑ q : Fin Q, (coins.prod law) (rbrFlipEvent q) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _q : Fin Q, ENNReal.ofReal (epsRbr : ℝ) := Finset.sum_le_sum fun q _ => hflip q
      _ = (Q : ENNReal) * ENNReal.ofReal (epsRbr : ℝ) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hsum : (coins.prod law) forged ≤
      (Q : ENNReal) * ENNReal.ofReal (epsRbr : ℝ) +
        ((Q : ENNReal) ^ 2) / ((2 ^ 512 : ℕ) : ENNReal) := by
    calc
      (coins.prod law) forged
          ≤ (coins.prod law) collisionEvent + (coins.prod law) (⋃ q : Fin Q, rbrFlipEvent q) := h1
      _ ≤ ((Q : ENNReal) ^ 2) / ((2 ^ 512 : ℕ) : ENNReal) +
            (Q : ENNReal) * ENNReal.ofReal (epsRbr : ℝ) := add_le_add hcoll h2
      _ = (Q : ENNReal) * ENNReal.ofReal (epsRbr : ℝ) +
            ((Q : ENNReal) ^ 2) / ((2 ^ 512 : ℕ) : ENNReal) := add_comm _ _
  have heq : (Q : ENNReal) * ENNReal.ofReal (epsRbr : ℝ) +
      ((Q : ENNReal) ^ 2) / ((2 ^ 512 : ℕ) : ENNReal) =
      ENNReal.ofReal (bcsForgingBound epsRbr Q : ℝ) := by
    unfold bcsForgingBound
    rw [Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_div, Rat.cast_pow,
      Rat.cast_natCast, Rat.cast_natCast]
    have hQnn : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
    have hepsR : (0 : ℝ) ≤ (epsRbr : ℝ) := by exact_mod_cast heps_nonneg
    have hterm1 : (Q : ENNReal) * ENNReal.ofReal (epsRbr : ℝ) =
        ENNReal.ofReal ((Q : ℝ) * (epsRbr : ℝ)) := by
      rw [← ENNReal.ofReal_natCast Q, ← ENNReal.ofReal_mul hQnn]
    have h512pos : (0 : ℝ) < ((2 ^ 512 : ℕ) : ℝ) := by positivity
    have hterm2 : ((Q : ENNReal) ^ 2) / ((2 ^ 512 : ℕ) : ENNReal) =
        ENNReal.ofReal ((Q : ℝ) ^ 2 / ((2 ^ 512 : ℕ) : ℝ)) := by
      rw [ENNReal.ofReal_div_of_pos h512pos, ENNReal.ofReal_pow hQnn,
        ENNReal.ofReal_natCast Q, ENNReal.ofReal_natCast (2 ^ 512)]
    rw [hterm1, hterm2, ← ENNReal.ofReal_add (mul_nonneg hQnn hepsR) (by positivity)]
  rw [← heq]
  exact hsum

/-- Helper converting `ENNReal.ofReal (Q / 2^128)` to `(2^128) * m <= Q`. -/
lemma work_128_of_ofReal_le {m : ENNReal} {Q : ℕ}
    (h : m ≤ ENNReal.ofReal (((Q : ℚ) / ((2 ^ 128 : ℕ) : ℚ) : ℚ) : ℝ)) :
    (2 : ENNReal) ^ 128 * m ≤ (Q : ENNReal) := by
  have hcast : ENNReal.ofReal (((Q : ℚ) / ((2 ^ 128 : ℕ) : ℚ) : ℚ) : ℝ) =
      (Q : ENNReal) / ((2 ^ 128 : ℕ) : ENNReal) := by
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast Q,
      ENNReal.ofReal_natCast (2 ^ 128)]
  rw [hcast] at h
  have hpow : ((2 ^ 128 : ℕ) : ENNReal) = (2 : ENNReal) ^ 128 := by norm_cast
  rw [hpow] at h
  have hne0 : (2 : ENNReal) ^ 128 ≠ 0 := by positivity
  have hnetop : (2 : ENNReal) ^ 128 ≠ ⊤ := by finiteness
  calc
    (2 : ENNReal) ^ 128 * m
        ≤ (2 : ENNReal) ^ 128 * ((Q : ENNReal) / (2 : ENNReal) ^ 128) :=
          mul_le_mul_of_nonneg_left h zero_le
    _ = (Q : ENNReal) := by
          rw [ENNReal.div_eq_inv_mul, ← mul_assoc, ENNReal.mul_inv_cancel hne0 hnetop, one_mul]

/-- Nonnegativity of `totalMultiRootRbrError` for any concrete schedule. -/
lemma totalMultiRootRbrError_nonneg (s : WhirSchedule) (R q w f : ℕ) :
    0 ≤ totalMultiRootRbrError errJohnson s R q w f := by
  have hfold : ∀ (l : List ℕ) (acc : ℚ) (step : ℚ → ℕ → ℚ),
      0 ≤ acc → (∀ a i, 0 ≤ a → 0 ≤ step a i) → 0 ≤ l.foldl step acc := by
    intro l
    induction l with
    | nil => intro acc step hacc _; simpa using hacc
    | cons x xs ih =>
      intro acc step hacc hstep
      exact ih (step acc x) step (hstep acc x hacc) hstep
  have honem : ∀ b, 0 ≤ oneMinusDeltaUpper b := by
    intro b
    unfold oneMinusDeltaUpper
    split_ifs <;> positivity
  unfold totalMultiRootRbrError epsMultiRootBatch totalRbrError
  refine add_nonneg (by positivity) ?_
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
  · unfold epsBatch; positivity
  · apply hfold _ _ _ le_rfl
    intro a i ha
    unfold epsFoldBlock errJohnson
    exact add_nonneg ha (by positivity)
  · apply hfold _ _ _ le_rfl
    intro a i ha
    unfold epsOod epsShift epsQuery
    exact add_nonneg (add_nonneg ha (by positivity))
      (add_nonneg (pow_nonneg (honem _) _) (by positivity))
  · unfold epsQuery
    exact pow_nonneg (honem _) _

/-- Direct ROM 128-bit work-to-forge security theorem on `InputIndexedOracle.law` for
    full WHIR Protocol-12 PBS (`blowup = 8, t_0 = 92`, `GoldilocksExtension4`):
    `(2 ^ 128) * (coins.prod law) forged ≤ Q` for every `Q ≤ 2 ^ 128`. -/
theorem whirPbs_blowup8_rom_128 {Tape : Type} [MeasurableSpace Tape]
    (coins : Measure Tape) {Q : ℕ} (hQ : Q ≤ 2 ^ 128)
    (forged collisionEvent : Set (Tape × World))
    (rbrFlipEvent : Fin Q → Set (Tape × World))
    (hcover : forged ⊆ collisionEvent ∪ ⋃ q : Fin Q, rbrFlipEvent q)
    (hcoll : (coins.prod law) collisionEvent ≤ ((Q : ENNReal) ^ 2) / ((2 ^ 512 : ℕ) : ENNReal))
    (hflip : ∀ q : Fin Q,
      (coins.prod law) (rbrFlipEvent q) ≤
        ENNReal.ofReal ((whirPbsTotalRbrError
          goldRole0PbsSchedule goldRole1PbsSchedule
          goldRole2PbsSchedule goldRole3PbsSchedule goldExt4Size : ℚ) : ℝ)) :
    (2 : ENNReal) ^ 128 * (coins.prod law) forged ≤ (Q : ENNReal) := by
  have hnn : 0 ≤ whirPbsTotalRbrError
      goldRole0PbsSchedule goldRole1PbsSchedule
      goldRole2PbsSchedule goldRole3PbsSchedule goldExt4Size := by
    unfold whirPbsTotalRbrError pbsAlgebraicPiopError
    refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (by positivity) ?_) ?_) ?_) ?_ <;>
      exact totalMultiRootRbrError_nonneg _ _ _ _ _
  apply work_128_of_ofReal_le
  exact (whir_rom_forging_measure_le coins Q _ hnn forged collisionEvent rbrFlipEvent
    hcover hcoll hflip).trans (ofReal_rat_le_of_le (whirPbs_blowup8_end_to_end_work_128 hQ))

/-- Direct ROM 128-bit work-to-forge security theorem on `InputIndexedOracle.law` for
    full WHIR Protocol-12 PBS (`blowup = 4, t_0 = 146`, `GoldilocksExtension4`):
    `(2 ^ 128) * (coins.prod law) forged ≤ Q` for every `Q ≤ 2 ^ 128`. -/
theorem whirPbs_blowup4_rom_128 {Tape : Type} [MeasurableSpace Tape]
    (coins : Measure Tape) {Q : ℕ} (hQ : Q ≤ 2 ^ 128)
    (forged collisionEvent : Set (Tape × World))
    (rbrFlipEvent : Fin Q → Set (Tape × World))
    (hcover : forged ⊆ collisionEvent ∪ ⋃ q : Fin Q, rbrFlipEvent q)
    (hcoll : (coins.prod law) collisionEvent ≤ ((Q : ENNReal) ^ 2) / ((2 ^ 512 : ℕ) : ENNReal))
    (hflip : ∀ q : Fin Q,
      (coins.prod law) (rbrFlipEvent q) ≤
        ENNReal.ofReal ((whirPbsTotalRbrError
          goldRole0Blowup4Schedule goldRole1Blowup4Schedule
          goldRole2Blowup4Schedule goldRole3Blowup4Schedule goldExt4Size : ℚ) : ℝ)) :
    (2 : ENNReal) ^ 128 * (coins.prod law) forged ≤ (Q : ENNReal) := by
  have hnn : 0 ≤ whirPbsTotalRbrError
      goldRole0Blowup4Schedule goldRole1Blowup4Schedule
      goldRole2Blowup4Schedule goldRole3Blowup4Schedule goldExt4Size := by
    unfold whirPbsTotalRbrError pbsAlgebraicPiopError
    refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (by positivity) ?_) ?_) ?_) ?_ <;>
      exact totalMultiRootRbrError_nonneg _ _ _ _ _
  apply work_128_of_ofReal_le
  exact (whir_rom_forging_measure_le coins Q _ hnn forged collisionEvent rbrFlipEvent
    hcover hcoll hflip).trans (ofReal_rat_le_of_le (whirPbs_blowup4_end_to_end_work_128 hQ))

/-- Direct ROM 128-bit work-to-forge security theorem on `InputIndexedOracle.law` for
    fast `k = 5, s = 3` WHIR Protocol-12 PBS (`blowup = 4, t_0 = 146`, `GoldilocksExtension4`):
    `(2 ^ 128) * (coins.prod law) forged ≤ Q` for every `Q ≤ 2 ^ 128`. -/
theorem whirPbs_fast_blowup4_rom_128 {Tape : Type} [MeasurableSpace Tape]
    (coins : Measure Tape) {Q : ℕ} (hQ : Q ≤ 2 ^ 128)
    (forged collisionEvent : Set (Tape × World))
    (rbrFlipEvent : Fin Q → Set (Tape × World))
    (hcover : forged ⊆ collisionEvent ∪ ⋃ q : Fin Q, rbrFlipEvent q)
    (hcoll : (coins.prod law) collisionEvent ≤ ((Q : ENNReal) ^ 2) / ((2 ^ 512 : ℕ) : ENNReal))
    (hflip : ∀ q : Fin Q,
      (coins.prod law) (rbrFlipEvent q) ≤
        ENNReal.ofReal ((whirPbsTotalRbrError
          goldRole0FastBlowup4Schedule goldRole1FastBlowup4Schedule
          goldRole2FastBlowup4Schedule goldRole3FastBlowup4Schedule goldExt4Size : ℚ) : ℝ)) :
    (2 : ENNReal) ^ 128 * (coins.prod law) forged ≤ (Q : ENNReal) := by
  have hnn : 0 ≤ whirPbsTotalRbrError
      goldRole0FastBlowup4Schedule goldRole1FastBlowup4Schedule
      goldRole2FastBlowup4Schedule goldRole3FastBlowup4Schedule goldExt4Size := by
    unfold whirPbsTotalRbrError pbsAlgebraicPiopError
    refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (by positivity) ?_) ?_) ?_) ?_ <;>
      exact totalMultiRootRbrError_nonneg _ _ _ _ _
  apply work_128_of_ofReal_le
  exact (whir_rom_forging_measure_le coins Q _ hnn forged collisionEvent rbrFlipEvent
    hcover hcoll hflip).trans (ofReal_rat_le_of_le (whirPbs_fast_blowup4_end_to_end_work_128 hQ))

end

end FormalProof4FHE.HasteBoots.WhirRomSecurity
