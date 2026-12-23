import FormalProof4FHE.LWE.GSWOneCircularSwitchMixedMoment

/-! # Attenuation and signed sums for rare column sets -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed.Erase.Packing.Random
open Restriction Prediction Interaction Security RecursiveQuadraticParameters
  GSWQuadraticPreimageParameters GSWSampling GSWSelfKey GSWQuadraticPreimageGSW



open Filter
open scoped Topology

noncomputable def price (k : ℕ) (C : Columns k) := rate (groups k) (cubic k) C ^ draws k

noncomputable def discount (k : ℕ) := (1 / ((k:ℝ)+1)) ^ draws k

theorem decay : negligible (fun k ↦ ENNReal.ofReal (discount k)) := by
  rw [negligible_ofReal_iff (fun _ ↦ by unfold discount; positivity)]
  intro b
  have hs : Tendsto (fun k : ℕ ↦ 1 / ((k:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun k : ℕ ↦ show (k:ℝ) ≤ k + 1 by linarith) tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by unfold discount; positivity) ?_ hs
  filter_upwards [eventually_ge_atTop (2^(b+1))] with k hk
  have he : k^b * (k+1) ≤ (k+1)^draws k := by
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ k) b)).trans ?_
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_log_of_pow_le (by decide) (by omega))
  rw [discount,div_pow,one_pow,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast he

theorem counts (k : ℕ) :
    (k+1)*cubic k * (cubic k).choose 2 ≤ (dimension k).choose 2 := by
  have hn : dimension k = 2 * (k+1)^5 := by
    simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension,scale]
  have he (n : ℕ) : n.choose 2 * 2 = n * (n-1) := by
    simpa using Nat.choose_succ_right_eq n 1
  apply le_of_mul_le_mul_right _ (by decide : (0:ℕ) < 2)
  rw [mul_assoc,he,he,hn,cubic]
  have ht : (k+1)^5 ≤ 2*(k+1)^5 - 1 := by
    have : 0 < (k+1)^5 := by positivity
    omega
  calc
    _ ≤ (k+1)*(k+1)^3 * ((k+1)^3 * (k+1)^3) := by gcongr; omega
    _ = (k+1)^5 * (k+1)^5 := by ring
    _ ≤ _ := Nat.mul_le_mul (by omega) ht

theorem cheap (k : ℕ) (C : Columns k) (hc : C.card ≤ cubic k) :
    rate (groups k) (cubic k) C ≤ 1 / ((k:ℝ)+1) := by
  have hn : 2 ≤ dimension k := by
    have hh : dimension k = 2 * (k+1)^5 := by
      simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
        RecursiveFeaturePublicKeyParameters.dimension, binaryDimension,scale]
    have : 0 < (k+1)^5 := by positivity
    omega
  have hp : 0 < ((dimension k).choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  refine (sparse _ _ (Block.fits k) C).trans ?_
  rw [← mul_div_assoc,div_le_div_iff₀ hp (by positivity),one_mul,mul_comm _ ((k:ℝ)+1),
    ← mul_assoc]
  exact_mod_cast (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (k+1) hc)).trans (counts k)

theorem small_price (k : ℕ) (C : Columns k) (hc : C.card ≤ cubic k) :
    price k C ≤ discount k :=
  pow_le_pow_left₀ (interval _ _ _).1 (cheap k C hc) _

noncomputable def rare (k : ℕ) := Finset.univ.filter
  (fun C : Columns k ↦ rate (groups k) (cubic k) C ≤ 1 / ((k:ℝ)+1))

theorem dense_size (k : ℕ) (C : Columns k) (h : C ∉ rare k) : cubic k < C.card :=
  lt_of_not_ge fun hh ↦ h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,cheap k C hh⟩)

variable {P : Polynomial ℕ} (A : ∀ k, ViewObserver k)

noncomputable def dense (k : ℕ) :=
  ∑ C ∈ (rare k)ᶜ, Interaction.coeff (retained A k) C * price k C

def levels (Q : Polynomial ℕ) (k : ℕ) : Prop :=
  ∀ C ∈ rare k, |∑ W ∈ rare k with price k C ≤ price k W,
    Interaction.coeff (retained A k) W| ≤ Q.eval k

theorem remove {Q : Polynomial ℕ} {k : ℕ} (h : levels A Q k) :
    |value A cubic k - dense A k| ≤ (Q.eval k : ℕ) * discount k := by
  have he := Internal.Shuffle.level_bound (rare k) (Interaction.coeff (retained A k))
    (price k) 0 (discount k) (Q.eval k : ℕ) (by positivity)
      (by unfold discount; positivity) (fun C hc ↦
        ⟨pow_nonneg (interval _ _ _).1 _,
          pow_le_pow_left₀ (interval _ _ _).1 (Finset.mem_filter.mp hc).2 _⟩) h
  simp only [sub_zero] at he
  unfold dense
  change |(∑ C, Interaction.coeff (retained A k) C * price k C) - _| ≤ _
  rw [← Finset.sum_add_sum_compl (rare k),add_sub_cancel_right]
  exact he

theorem dense_iff (hl : Hard cubic) (hd : Small A P)
    (Q : Polynomial ℕ) (hq : ∀ᶠ k in atTop, levels A Q k) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (A k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |dense A k|) := by
  rw [circular_iff A hl hd Block.fits]
  have hb : negligible (fun k ↦ ENNReal.ofReal (((Q.eval k : ℕ) : ℝ) * discount k)) := by
    refine negligible_of_le ?_ (negligible_polynomial_mul decay Q)
    intro k
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  constructor <;> intro hh <;>
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hh hb) <;>
    filter_upwards [hq] with k hk
  all_goals
    apply ENNReal.ofReal_le_ofReal
    have he := (abs_abs_sub_abs_le _ _).trans (remove A hk)
    linarith [(abs_le.mp he).1,(abs_le.mp he).2]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed.Erase.Packing.Random
