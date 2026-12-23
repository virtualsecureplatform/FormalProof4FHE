import FormalProof4FHE.LWE.GSWOneCircularDirectRandomFamily

/-! # One uniform bit challenge with a public random skipped set -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original.PrefixGame.Shared.Random
open GSWSampling GSWSelfKey Prediction Restriction Interaction Extrapolate BinaryGuessCheck

section Finite
variable {n d : ℕ} (h : d ≤ n) (S : Groups d) {q : ℕ} [NeZero q]
  (g : GSWGadget.Parameters q) (p : ℕ) (D : Observer g n p)
  (χ : ProbComp (ZMod q)) (R rounds : ℕ)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)
local notation "U" => UniformInterval.draw q R
local notation "W" => UniformInterval.sample q R rounds

variable [NeZero d] {m : ℕ} (hm : m ≤ d)

def play (v : Fin d) : ProbComp Bool :=
  if v ∈ Sᶜ then game h S g p D χ v else signedChoice (pure true) (pure true)

def roundGame (S : Groups d) : ProbComp Bool := do
  let v ← $ᵗ Fin d
  play h S g p D χ v

def trial : ProbComp Bool := do
  let A ← Unrank.sampler d m hm
  roundGame h g p D χ A.val

omit [NeZero d] in
theorem play_eq (v : Fin d) :
    (Pr[= true | play h S g p D χ v]).toReal - 1/2 =
      if v ∈ Sᶜ then (Pr[= true | game h S g p D χ v]).toReal - 1/2 else 0 := by
  unfold play
  split
  · rfl
  rw [probOutput_true_signedChoice]
  ring

theorem round_eq :
    (d:ℝ) * ((Pr[= true | roundGame h g p D χ S]).toReal - 1/2) = groupBias h S g p D χ := by
  rw [roundGame, BlockBinary.probOutput_bind_uniform_fintype_toReal, Fintype.card_fin,
    mul_sub, mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne d)]
  have he := Finset.sum_sub_distrib (s := Finset.univ)
    (f := fun v ↦ (Pr[= true | play h S g p D χ v]).toReal) (g := fun _ ↦ (1/2:ℝ))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  rw [← he]
  simp_rw [play_eq]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, groupBias]

theorem trial_score :
    (Pr[= true | trial h g p D χ hm]).toReal =
      𝔼 A ∈ layer d m, (Pr[= true | roundGame h g p D χ A]).toReal := by
  let _ : NeZero (d.choose m) := ⟨(Nat.choose_pos hm).ne'⟩
  let T := fun A : Groups d ↦ fun _ : Unit ↦ roundGame h g p D χ A
  have he : trial h g p D χ hm =
      Binomial.sampleAt d m hm (fun k ↦ T (Unrank.decode d m k).val) () :=
    Unrank.sampler_bind d m hm T ()
  rw [he, Binomial.sampleAt_eq, draw, BlockBinary.probOutput_bind_uniform_fintype_toReal,
    Fintype.card_fin, layer_expect, mean]
  have hs := (Equiv.ofBijective _ (Unrank.bijective d m)).sum_comp
    (fun A ↦ (Pr[= true | roundGame h g p D χ A.val]).toReal)
  change (∑ i : Fin (d.choose m), (Pr[= true |
    roundGame h g p D χ (Unrank.decode d m i).val]).toReal) = _ at hs
  unfold T
  rw [hs]
  exact congrArg (· / (d.choose m : ℝ)) (Finset.sum_attach (layer d m)
    (fun A ↦ (Pr[= true | roundGame h g p D χ A]).toReal))

theorem trial_eq :
    (d:ℝ) * ((Pr[= true | trial h g p D χ hm]).toReal - 1/2) = remaining h g p D χ m := by
  rw [trial_score, ← Finset.expect_const (inhabited hm) (1/2:ℝ), ← Finset.expect_sub_distrib,
    Finset.mul_expect, remaining]
  exact Finset.expect_congr rfl fun A _ ↦ round_eq h A g p D χ
end Finite

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
variable {d : ℕ → ℕ} [∀ k, NeZero (d k)] (h : ∀ k, d k ≤ dimension k)
  (D : ∀ k, ViewObserver k) (c : ℕ)

noncomputable def bias (k : ℕ) :=
  (Pr[= true | trial (h k) (native k) (publicSamples k) (D k) (fresh k)
    (show removed c (d k) k ≤ d k from min_le_left _ _)]).toReal - 1/2

theorem circular_iff_trial (hc : negligible (fun k ↦ ENNReal.ofReal (Shared.narrowCost h D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |bias h D c k|) := by
  rw [sqrt_log_cutoff h D c hc]
  have he (k : ℕ) : |early h D (fun t ↦ removed c (d t) t) k| = (d k:ℝ) * |bias h D c k| := by
    unfold early bias
    rw [← trial_eq _ _ _ _ _ (show removed c (d k) k ≤ d k from min_le_left _ _),
      abs_mul, abs_of_nonneg (Nat.cast_nonneg (d k) : (0:ℝ) ≤ _)]
  constructor
  · intro ha
    refine negligible_of_le ?_ ha
    intro k
    rw [he]
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (abs_nonneg _)
      (by exact_mod_cast NeZero.pos (d k)))
  · intro hb
    refine negligible_of_le ?_ (negligible_polynomial_mul hb size)
    intro k
    rw [he, size_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h k))
      (abs_nonneg _))


end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original.PrefixGame.Shared.Random
