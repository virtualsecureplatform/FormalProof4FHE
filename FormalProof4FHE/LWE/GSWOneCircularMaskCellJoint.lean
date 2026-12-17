import FormalProof4FHE.LWE.GSWOneCircularMaskCellOrdinary

/-! # An ordinary LWE challenge with the other key columns as auxiliary input -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate
  GSWStoredSecurityView GSWMixedStoredView

variable {q n : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (g : GSWGadget.Parameters q)
  (p : ℕ) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)
local notation "Coins" => Fin (errorCount g n p) → ZMod q
local notation "J" => jointLayout g n p

variable [NeZero (errorCount g n p)]

def joint (b : Bool) : ProbComp (Fin M × Raw) := do
  let c ← $ᵗ Fin M
  let X ← sample χ g p c b
  return (c, X)

def distinguish (Y : Fin M × Raw) :=
  Color.mix (compareAt g p (observer g p D) Y.1) Y.2

theorem joint_score (b : Bool) :
    score (joint (n := n) χ g p b) (distinguish g p D) =
      𝔼 c, score (sample χ g p c b) (Color.mix (compareAt g p (observer g p D) c)) := by
  unfold score joint
  simp only [bind_assoc, pure_bind]
  rw [BlockBinary.probOutput_bind_uniform_fintype_toReal, Fintype.expect_eq_sum_div_card]
  rfl

omit [NeZero M] in
theorem original_gap (c : Fin M) (z : ZMod q) :
    score (real g n p χ) D - score (real g n p χ) (fun X ↦ D (modify g p c z X)) =
      𝔼 s, contrast χ g p D s c z (stamp g p s) := by
  rw [Complement.real_score, Complement.real_score, ← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  have he : Complement.mark g p (fun X ↦ D (modify g p c z X)) s =
      offset g p D (stamp g p s + shift g p {c} (fun _ ↦ z)) := by
    funext X
    simp only [Complement.mark, liftObserver, modify, offset, readView_storeTranscript, add_assoc]
  rw [he]
  rfl

theorem one_score :
    score (one (n := n) χ g p) D =
      𝔼 c, 𝔼 z, score (real g n p χ) (fun X ↦ D (modify g p c z X)) := by
  rw [← show score (real g n p χ)
    (Color.mix (fun c : Fin M ↦ Color.mix (fun z : ZMod q ↦ fun X ↦ D (modify g p c z X)))) =
    score (one (n := n) χ g p) D by
      unfold score one
      simp only [bind_assoc, pure_bind]
      rfl]
  simp only [Square.mix_score]

noncomputable def ordinaryGap :=
  delta (joint (n := n) χ g p false) (joint (n := n) χ g p true) (distinguish g p D)

theorem ordinary_eq : bias χ g p D = 2 * ordinaryGap χ g p D := by
  rw [ordinaryGap, delta, joint_score, joint_score, ← Finset.expect_sub_distrib]
  have ht := gap_at χ g p (observer g p D)
  unfold delta at ht
  simp only [Square.mix_score, ← Finset.expect_sub_distrib, Finset.mul_expect, ht]
  simp only [← original_gap,
    Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]
  rw [bias, delta, one_score]

theorem ordinary_reduction :
    delta (real g n p χ) (zero g n p χ) D - 2 * (M:ℝ)^2 * ordinaryGap χ g p D =
      2 * delta (LearningWithErrors.distr (binary n M χ))
        (LearningWithErrors.uniformDistr (binary n M χ)) (challenge g p D) := by
  rw [← reduction, ordinary_eq]
  ring

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

local instance count_pos (k : ℕ) : NeZero (count k) :=
  ⟨by unfold count errorCount publicSamples; omega⟩

variable (A : ∀ k, ViewObserver k)
noncomputable def ordinary (k : ℕ) :=
  ordinaryGap (fresh k) (native k) (publicSamples k) (A k)

theorem circular_iff_ordinary
    (hc : negligible (fun k ↦ ENNReal.ofReal (Prefix.narrowCost (d := dimension) (tester A) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (A k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |ordinary A k|) := by
  rw [circular_iff_single A hc]
  have he (k : ℕ) : |single A k| = 2 * |ordinary A k| := by
    rw [single, ordinary_eq, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    rfl
  simp_rw [he, two_mul]
  constructor
  · intro h
    refine negligible_of_le ?_ h
    intro k
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (abs_nonneg _))
  · intro h
    exact negligible_ofReal_add h h

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell
