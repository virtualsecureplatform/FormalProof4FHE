import FormalProof4FHE.LWE.GSWOneCircularSwitchMixedSweepGrowing

/-! # Concentration on columns hit by almost every random block -/

open OracleComp Filter
open scoped FormalProof4FHE BigOperators ENNReal Topology
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed.Erase.Packing.Random.Grid.Sweep.Growing
open GSWSampling GSWSelfKey Restriction Prediction Interaction Security RecursiveQuadraticParameters
  GSWQuadraticPreimageParameters


theorem half {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) {c : ℕ}
    (hc : 1 ≤ c * (1-p)) : p^c ≤ 1/2 := by
  have hx := one_add_mul_le_pow (show -2 ≤ 1-p by linarith [hp.2]) c
  have he : p^c * (1+(1-p))^c ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg hp.1 (by linarith [hp.2])) (by nlinarith [sq_nonneg (1-p)])
  linarith [mul_le_mul_of_nonneg_left
    (show (2:ℝ) ≤ (1+(1-p))^c by linarith) (pow_nonneg hp.1 c)]

noncomputable def boundAt (c k : ℕ) :=
  (1/2:ℝ)^(c * bits (Security.count k))

theorem decay {g : ℕ → ℕ} (hg : Tendsto g atTop atTop) :
    negligible (fun k ↦ ENNReal.ofReal (boundAt (g k) k)) := by
  rw [negligible_ofReal_iff (fun _ ↦ by unfold boundAt; positivity)]
  intro b
  have hs : Tendsto (fun k : ℕ ↦ 1 / ((k:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun k : ℕ ↦ show (k:ℝ) ≤ k + 1 by linarith) tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by unfold boundAt; positivity) ?_ hs
  filter_upwards [hg.eventually (eventually_ge_atTop (b+1))] with k hk
  have hm : k ≤ Security.count k := by unfold Security.count errorCount publicSamples; omega
  have he : k+1 ≤ 2^bits (Security.count k) :=
    (show k+1 ≤ (Security.count k+1)*2 by omega).trans
      (Nat.lt_pow_succ_log_self Nat.one_lt_two _).le
  have hl : k^b*(k+1) ≤ 2^(g k * bits (Security.count k)) := by
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ k) b)).trans ?_
    rw [← pow_succ,Nat.mul_comm (g k),pow_mul]
    exact (Nat.pow_le_pow_left he _).trans (Nat.pow_le_pow_right (by positivity) hk)
  rw [boundAt,div_pow,one_pow,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast hl

noncomputable def weightAt (c k : ℕ) (C : Columns k) :=
  multiplier (widthAt c (Grid.size k)) (rounds c (Security.count k))
    (rate (groups k) (cubic k) C)

def missed (c k : ℕ) (C : Columns k) : Prop :=
  1 ≤ c * (1 - rate (groups k) (cubic k) C)

theorem short {c k : ℕ} {C : Columns k} (h : missed c k C) :
    weightAt c k C ∈ Set.Icc (0:ℝ) (boundAt c k) := by
  have hp := interval (groups k) (cubic k) C
  have hu := interval_bound c (Security.count k) (widthAt c (Grid.size k)) hp
  refine ⟨hu.1,hu.2.trans ?_⟩
  have ht : c*(c*bits (Security.count k)) ≤ rounds c (Security.count k) := by
    rw [← Nat.mul_assoc,rounds]
    exact Nat.mul_le_mul_right _ (by unfold repeats; nlinarith)
  refine (pow_le_pow_of_le_one hp.1 hp.2 ht).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg hp.1 _) (half hp h) _

def large (c k : ℕ) := (Internal.Shuffle.small (Security.count k) (c*Grid.size k))ᶜ

open scoped Classical
noncomputable def light (c k : ℕ) := (large c k).filter (missed c k)

noncomputable def heavy (c k : ℕ) := large c k \ light c k

theorem near {c k : ℕ} {C : Columns k} (h : C ∈ heavy c k) :
    c*(k+1)^2 < C.card ∧ c * (1 - rate (groups k) (cubic k) C) < 1 := by
  obtain ⟨hl,hh⟩ := Finset.mem_sdiff.mp h
  refine ⟨?_,lt_of_not_ge fun he ↦ hh (Finset.mem_filter.mpr ⟨hl,he⟩)⟩
  exact lt_of_not_ge fun hx ↦ Finset.mem_compl.mp hl (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hx⟩)

variable (A : ∀ k, ViewObserver k)

def moderate (Q : Polynomial ℕ) (c k : ℕ) : Prop :=
  ∀ C ∈ light c k, |∑ W ∈ light c k with weightAt c k C ≤ weightAt c k W,
    Interaction.coeff (retained A k) W| ≤ Q.eval k

noncomputable def high (c k : ℕ) :=
  ∑ C ∈ heavy c k, Interaction.coeff (retained A k) C * weightAt c k C

theorem discard {Q : Polynomial ℕ} {c k : ℕ} (h : moderate A Q c k) :
    |Sweep.tail A cubic Grid.size c k - high A c k| ≤ (Q.eval k : ℕ) * boundAt c k := by
  have he := Internal.Shuffle.level_bound (light c k) (Interaction.coeff (retained A k))
    (weightAt c k) 0 (boundAt c k) (Q.eval k : ℕ) (by positivity)
      (by unfold boundAt; positivity) (fun C hc ↦ short (Finset.mem_filter.mp hc).2) h
  simp only [sub_zero] at he
  have hs : light c k ⊆ large c k := Finset.filter_subset _ _
  change |(∑ C ∈ large c k, Interaction.coeff (retained A k) C * weightAt c k C) - _| ≤ _
  rw [← Finset.sum_sdiff hs,high,heavy,add_sub_cancel_left]
  exact he

theorem high_iff {P : Polynomial ℕ} (hA : Small A P)
    {g : ℕ → ℕ} (ht : Tendsto g atTop atTop) (hg : controls cubic Grid.size g)
    (Q : Polynomial ℕ) (hq : ∀ᶠ k in atTop, moderate A Q (g k) k) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (A k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |high A (g k) k|) := by
  have ha : ∀ᶠ k in atTop, 0 < g k ∧ g k ≤ g k :=
    (ht.eventually (eventually_ge_atTop 1)).mono fun _ hk ↦ ⟨hk,le_rfl⟩
  rw [circular_iff hg ha A hA]
  have hb : negligible (fun k ↦ ENNReal.ofReal (((Q.eval k : ℕ) : ℝ) * boundAt (g k) k)) := by
    refine negligible_of_le ?_ (negligible_polynomial_mul (decay ht) Q)
    intro k
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  constructor <;> intro hh <;>
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hh hb) <;>
    filter_upwards [hq] with k hk
  all_goals
    apply ENNReal.ofReal_le_ofReal
    have he := (abs_abs_sub_abs_le _ _).trans (discard A hk)
    linarith [(abs_le.mp he).1,(abs_le.mp he).2]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed.Erase.Packing.Random.Grid.Sweep.Growing
