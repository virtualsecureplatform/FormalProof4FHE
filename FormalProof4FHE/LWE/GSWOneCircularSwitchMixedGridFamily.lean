import FormalProof4FHE.LWE.GSWOneCircularSwitchMixedSparse

/-! # A near-quadratic cutoff for individual GSW columns -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed.Erase.Packing.Random.Grid
open Restriction Prediction Interaction Security RecursiveQuadraticParameters
  GSWQuadraticPreimageParameters GSWSampling GSWSelfKey GSWQuadraticPreimageGSW


open Extrapolate

variable {P : Polynomial ℕ} (A : ∀ k, ViewObserver k)

def size (k : ℕ) := (k+1)^2
def cutoff (k : ℕ) := limit (Security.count k) (size k)

theorem low {k : ℕ} (C : Columns k) (hc : C.card ≤ cutoff k) :
    12 * (size k : ℝ) * rate (groups k) (cubic k) C ≤ 1 := by
  have hn : 2 ≤ dimension k := by
    have hh : dimension k = 2 * (k+1)^5 := by
      simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
        RecursiveFeaturePublicKeyParameters.dimension, binaryDimension,scale]
    have : 0 < (k+1)^5 := by positivity
    omega
  have hp : 0 < ((dimension k).choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have h₁ : 12 * C.card ≤ size k := by
    have hh : C.card ≤ size k / 12 := hc.trans (min_le_left _ _)
    omega
  have h₂ : 12 * size k * C.card ≤ (k+1)*cubic k := by
    calc
      _ = 12 * C.card * size k := by ring
      _ ≤ size k * size k := Nat.mul_le_mul_right _ h₁
      _ = _ := by unfold size cubic; ring
  refine (mul_le_mul_of_nonneg_left (sparse _ _ (Block.fits k) C) (by positivity)).trans ?_
  rw [← mul_assoc,← mul_div_assoc,div_le_iff₀ hp,one_mul]
  exact_mod_cast (Nat.mul_le_mul_right _ h₂).trans (counts k)

theorem bounded (k : ℕ) (C : Columns k) : |retained A k C| ≤ 1 := by
  unfold retained
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun _ _ ↦ ?_)
  have hp (X : ProbComp Bool) : (Pr[= true | X]).toReal ≤ 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  unfold withoutBlock response complete score
  rw [abs_sub_le_iff]
  exact ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans (hp _),
    (sub_le_self _ ENNReal.toReal_nonneg).trans (hp _)⟩

noncomputable def remainder (k : ℕ) :=
  above (groups k) (retained A k) (cubic k) (2*size k) (cutoff k)

theorem tail_error (k : ℕ) :
    |weightSum (groups k) (retained A k) (cubic k) (2*size k) - remainder A k| ≤
      ((2*(2*size k)+1 : ℕ) : ℝ) * (1/2:ℝ)^size k :=
  trim _ _ (by unfold size; positivity) (bounded A k) (budget _ _) low

theorem erased (hl : Hard cubic) (hd : Small A P) :
    ∃ b : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (b k)) ∧
      ∀ k S, S ∈ Interaction.layer (dimension k) (cubic k) → ∀ C : Columns k,
        Disjoint C (groups k S) → |retained A k C| ≤ b k := by
  obtain ⟨b,hb,h⟩ := uniform_menu P 1 hl
  refine ⟨b,hb,fun k ↦ ?_⟩
  intro S hs C hc
  have hs' : cubic k ≤ S.card := (Finset.mem_powersetCard.mp hs).2.ge
  let e := Interaction.layout hs'
  have hu : covers (native k) (publicSamples k) e Cᶜ := by
    intro c hnc
    apply covers_group _ _ hs'
    exact Finset.disjoint_left.mp hc (by simpa using hnc)
  have hh : Controlled (native k) (publicSamples k) e (fresh k) (A k) (b k) := by
    intro a u
    exact h k _ (hd k) e (fun _ ↦ a) (fun _ ↦ u) (fun _ ↦ ⟨0,by simp⟩)
  have hx (u : Bits (dimension k)) : Parity.combine u Parity.emptyBits = u := by
    funext i; simp [Parity.combine,Parity.emptyBits]
  unfold retained
  refine (Finset.abs_expect_le _ _).trans ?_
  simpa only [hx] using arbitrary _ _ e _ _ hh _ hu Parity.emptyBits


noncomputable def cost : Polynomial ℕ := 2*(2*(Polynomial.X + 1)^2)+1

theorem approximation (hl : Hard cubic) (hd : Small A P) :
    negligible (fun k ↦ ENNReal.ofReal |retained A k Finset.univ - remainder A k|) := by
  obtain ⟨b,hb,h⟩ := erased A hl hd
  have he : negligible (fun k ↦ ENNReal.ofReal ((1/2:ℝ)^size k)) := by
    refine negligible_of_le ?_ DiscreteGaussianTail.half_pow_negligible
    intro k
    apply ENNReal.ofReal_le_ofReal
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by unfold size; nlinarith)
  refine negligible_of_le ?_ (negligible_polynomial_mul (negligible_ofReal_add hb he) cost)
  intro k
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    show cost.eval k = 2*(2*size k)+1 by simp [cost,size]]
  apply ENNReal.ofReal_le_ofReal
  have hn : (Interaction.layer (dimension k) (cubic k)).Nonempty := by
    rw [← Finset.card_pos,Interaction.count]
    exact Nat.choose_pos (Block.fits k)
  obtain ⟨S,hS⟩ := hn
  have hb0 := (abs_nonneg _).trans (h k S hS ∅ (by simp))
  rw [mul_add]
  exact (abs_sub_le _ _ _).trans (add_le_add
    (close _ _ hb0 (Block.fits k) (h k) (by unfold size; positivity)) (tail_error A k))

theorem unit (k : ℕ) (C : Columns k) :
    |factor (2*size k) (rate (groups k) (cubic k) C)| ≤ 1 := by
  have hp := interval (groups k) (cubic k) C
  have hn := sub_nonneg.mpr hp.2
  rw [factor,GridRecursion.average,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact (Extrapolate.decreasing_bound _ _ _ (fun _ ↦ pow_nonneg hn _)
    (fun _ _ h ↦ pow_le_pow_of_le_one hn (sub_le_self _ hp.1) h)).trans_eq (pow_zero _)

theorem circular_iff (hl : Hard cubic) (hd : Small A P) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (A k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remainder A k|) := by
  have he (k : ℕ) :
      abs (advantage (native k) (dimension k) (publicSamples k) (fresh k) (A k) -
        |remainder A k|) ≤ |retained A k Finset.univ - remainder A k| := by
    rw [full]
    exact abs_abs_sub_abs_le _ _
  constructor <;> intro hh <;>
    refine negligible_of_le ?_ (negligible_ofReal_add hh (approximation A hl hd)) <;>
    intro k <;> apply ENNReal.ofReal_le_ofReal <;>
    linarith [(abs_le.mp (he k)).1,(abs_le.mp (he k)).2]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed.Erase.Packing.Random.Grid
