import FormalProof4FHE.LWE.GSWOneCircularTangentStability

/-! # Transferring the grid criterion to fresh GSW rows -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Fresh
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Recycle Reduction

variable (D : ∀ k, ViewObserver k)

noncomputable def acceptance (k : ℕ) (S : Interaction.Groups (dimension k)) :=
  𝔼 s, Extrapolate.score
    (draw (target (Slot.full k) (cutoff k) (native k) (publicSamples k) S)
      (wideRadius k) (retries k) s 0)
    (Restriction.reduce (Slot.full k) (native k) (publicSamples k) (D k))

noncomputable def remainder (k : ℕ) :=
  Grid.transform (acceptance D k) (sourceDimension k) (scale k)

noncomputable def penalty (k : ℕ) :=
  Core.floodCost dimension k + Core.floodCost dimension k +
    Recycle.cost ((dimension k).choose 2) (count k)
      (Fintype.card (Vec (modulus k) (dimension k)))

theorem penalty_decay : negligible (fun k ↦ ENNReal.ofReal (penalty k)) := by
  have hf := Core.flood_negligible (d := dimension) (fun _ ↦ le_rfl)
  refine negligible_ofReal_add (negligible_ofReal_add hf hf) ?_
  apply Core.hash_negligible (Filter.Eventually.of_forall fun _ ↦ min_le_left _ _)
  intro k
  simp only [Vec, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  exact Nat.pow_le_pow_right (NeZero.pos _) (Nat.le_succ _)

theorem twice (m R rounds b w N : ℕ) :
    loss m R rounds (N*(b+w+w)+w) ≤
      loss m R rounds (N*(b+w)+w) + loss m R rounds (N*(b+w)+w) := by
  unfold loss
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [add_add_add_comm, ← add_div]
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (show N*(b+w+w)+w ≤ N*(b+w)+w+(N*(b+w)+w) by nlinarith)
  · exact le_add_of_nonneg_right (by positivity)

theorem approximation (k : ℕ) (hk : 7 ≤ k) :
    |Grid.remaining D k - remainder D k| ≤ ((2*scale k+1 : ℕ) : ℝ) * penalty k := by
  have hn := Interaction.size k
  let K := High.observer Slot.full D k
  refine Grid.stable (Clique.response (narrow k) (cutoff k) K) (acceptance D k)
    (Extrapolate.score ($ᵗ BatchTranscript (ZMod (modulus k)) (dimension k)
      ((dimension k).choose 2)) K) (penalty k) (scale_pos k) (by omega) ?_
  intro S
  have h := comparison (Slot.full k) (cutoff k) (native k) (publicSamples k)
    (narrow k) (wideRadius k) (retries k) (D k) (tolerance k) (narrowPrecision k)
    rfl (Product.scale_bound k (by omega)) (narrow_support_bound k)
    (SingleScale.tolerance_bound k hk) S
  exact h.trans (add_le_add (twice _ _ _ _ _ _) le_rfl)

theorem circular_iff_fresh
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hc : negligible (fun k ↦ ENNReal.ofReal (Grid.cost D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remainder D k|) := by
  rw [Grid.circular_iff_grid D hz hc]
  apply Internal.Shuffle.transfer
  let P : Polynomial ℕ := 2 * (Polynomial.X + 1) + 1
  refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul penalty_decay P)
  filter_upwards [Filter.eventually_ge_atTop 7] with k hk
  have he : P.eval k = 2 * scale k + 1 := by simp [P, scale]
  rw [he, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (approximation D k hk)

theorem clean (k : ℕ) : acceptance D k ∅ =
    Extrapolate.score (real (native k) (dimension k) (publicSamples k) (fresh k)) (D k) := by
  have ht : target (Slot.full k) (cutoff k) (native k) (publicSamples k) ∅ =
      Restriction.internal (Slot.full k) (native k) (publicSamples k) := by
    funext s
    have hz : outer (cutoff k) (offset (q := modulus k) s ∅) = 0 := by
      funext c
      simp [edge]
    rw [target, hz]
    let X : BatchTranscript (ZMod (modulus k)) (dimension k) ((dimension k).choose 2) := 0
    have he := congrArg Prod.snd (compiler (Slot.full k) (cutoff k) (native k)
      (publicSamples k) 0 X)
    simp only [add_zero, Prod.mk.eta] at he
    have hzero := add_left_cancel (a := (Core.compiler (Slot.full k) (cutoff k)
      (native k) (publicSamples k) X).2) (he.symm.trans (add_zero _).symm)
    rw [hzero, add_zero]
  have hl := Core.block_law (Slot.full k) (native k) (publicSamples k)
    (wideRadius k) (retries k) (D k)
  unfold acceptance Extrapolate.score
  rw [ht, fresh, ← probOutput_congr rfl hl, Core.block, bind_assoc,
    BlockBinary.probOutput_bind_uniform_fintype_toReal, Fintype.expect_eq_sum_div_card]

theorem circular_of_prefix
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hc : negligible (fun k ↦ ENNReal.ofReal (Grid.cost D k)))
    (P : Polynomial ℕ)
    (hp : ∀ᶠ k in Filter.atTop, ∀ m ≤ dimension k / 2 + 1,
      |Grid.prefixSum (acceptance D k) (scale k) m| ≤ ((P.eval k : ℕ) : ℝ) * 2^(scale k / 6)) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  rw [circular_iff_fresh D hz hc]
  exact Grid.prefix_decay (acceptance D) P hp

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Fresh
