import FormalProof4FHE.LWE.GSWOneCircularTangentEnergy

/-! # A shared-vector criterion for the fresh stored key -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Recycle

theorem mean_square {β : Type} [Fintype β] [Nonempty β] (f : β → ℝ) :
    (𝔼 i, f i)^2 ≤ 𝔼 i, (f i)^2 := by
  let μ := 𝔼 i, f i
  have h : 0 ≤ 𝔼 i, ((f i)^2 - 2*μ*f i + μ^2) :=
    Finset.expect_nonneg fun i _ ↦ by nlinarith [sq_nonneg (f i - μ)]
  rw [Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect,
    Finset.expect_const Finset.univ_nonempty] at h
  change μ^2 ≤ _
  change 0 ≤ _ - 2*μ*μ + μ^2 at h
  linarith

theorem deviation {β : Type} [Fintype β] [Nonempty β] (x : ℝ) (f : β → ℝ) :
    (|x| - 𝔼 i, |x - f i|)^2 ≤ 𝔼 i, (f i)^2 := by
  have he : |x| - (𝔼 i, |x - f i|) = 𝔼 i, (|x| - |x - f i|) := by
    rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]
  rw [he]
  refine (mean_square _).trans (Finset.expect_le_expect fun i _ ↦ ?_)
  have h := abs_abs_sub_abs_le x (x - f i)
  rw [sub_sub_cancel] at h
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

variable {m : ℕ → ℕ}
  (e : ∀ k, Fin (m k) ⊕ Fin (dimension k - m k) ≃ Fin (dimension k))
  (D : ∀ k, ViewObserver k)
  {β : ℕ → Type} [∀ k, Fintype (β k)] [∀ k, SampleableType (β k)]
  (v : ∀ k, β k → Vec (modulus k) (dimension k - m k))

noncomputable def response (k : ℕ) :=
  value (cutoff k) (narrow k) (High.observer Slot.full D k) 0

noncomputable def conditional (k : ℕ) (i : β k) :=
  average (cutoff k) (e k) (narrow k) (High.observer Slot.full D k) (v k i)

noncomputable def spread (k : ℕ) := 𝔼 i, |response D k - conditional e D v k i|

def challenge (k : ℕ) :=
  pooled (cutoff k) (e k) (narrow k) (High.observer Slot.full D k) (v k)

noncomputable def cost (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (m k) ((dimension k).choose 2) (narrow k))
    (challenge e D v k)

theorem pooled_energy (k : ℕ) :
    𝔼 i, (conditional e D v k i)^2 = 2 * cost e D v k :=
  energy _ _ _ _ _

theorem table_eq (k : ℕ) : Core.tableGap Slot.full D k = |response D k| :=
  (origin (cutoff k) (narrow k) (High.observer Slot.full D k)).symm

theorem error (hc : negligible (fun k ↦ ENNReal.ofReal (cost e D v k))) :
    negligible (fun k ↦ ENNReal.ofReal |Core.tableGap Slot.full D k - spread e D v k|) := by
  refine SearchFiber.decay_of_square _ (fun _ ↦ abs_nonneg _) ?_
  refine negligible_of_le ?_ (negligible_ofReal_add hc hc)
  intro k
  apply ENNReal.ofReal_le_ofReal
  rw [sq_abs, table_eq, ← two_mul, ← pooled_energy]
  exact deviation _ _

theorem circular_iff_spread
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hc : negligible (fun k ↦ ENNReal.ofReal (cost e D v k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (spread e D v k)) := by
  have he := error e D v hc
  rw [Core.circular_iff_block Slot.full D
    (Filter.Eventually.of_forall fun _ ↦ min_le_left _ _) Slot.same hz]
  constructor
  · intro ht
    refine negligible_of_le ?_ (negligible_ofReal_add ht he)
    intro k
    apply ENNReal.ofReal_le_ofReal
    exact sub_le_iff_le_add'.mp (by rw [← neg_sub]; exact neg_le_abs _)
  · intro ht
    refine negligible_of_le ?_ (negligible_ofReal_add ht he)
    intro k
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp (le_abs_self _))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent
