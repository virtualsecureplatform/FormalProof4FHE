import FormalProof4FHE.LWE.GSWOneCircularDirectOriginalPrefixFamily

/-! # Squared conditional bias of each later prediction -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original.PrefixGame
open GSWSampling GSWSelfKey Prediction Restriction Interaction GSWQuadraticPreimageGSW Extrapolate
  BinaryGuessCheck

variable {q n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)

variable (D : Observer g n p) (χ : ProbComp (ZMod q)) {d : ℕ} (h : d ≤ n)
local notation "L" => LearningWithErrors.distr (binary d (M+M) χ)
local notation "I" => LearningWithErrors.uniformDistr (binary d (M+M) χ)

def contrast (v : Fin n) (s : Bits n) :=
  signed 0 (partialTest g p D v.val s) (partialTest g p D (v.val+1) s)

def check (v : Fin n) (s : Bits n) := Twin.check (contrast g p D v s)

def double (v : Fin n) := Prefix.pad h (check g p D v)

noncomputable def change (s : Bits n) (v : Fin n) :=
  stage g p χ D s v.val - stage g p χ D s (v.val+1)

theorem conditional (v : Fin n) (s : Bits n) :
    score (Twin.fixed χ (M+M) s) (check g p D v s) =
      1/2 + (change g p D χ s v)^2 / 16 := by
  rw [check, Square.check_real, contrast, delta_signed, delta, delta, null, null,
    score_eq, score_eq, change]
  ring

theorem squared (v : Fin n) (hv : d ≤ v.val) :
    delta L I (double g p D h v) = 𝔼 s, (change g p D χ s v)^2 / 16 := by
  have hr := Prefix.real_law h χ (check g p D v) (by
    intro a b
    simp only [check, contrast, independent g p D h v.val hv,
      independent g p D h (v.val+1) (by omega)])
  have hu := Prefix.uniform_law h χ (check g p D v)
  have he : evalDist (Pair.instanceDraw n (M+M) χ >>= fun x ↦ check g p D v x.1 x.2) =
      evalDist (do
        let s ← $ᵗ Bits n
        Twin.fixed χ (M+M) s >>= check g p D v s) := by
    simp only [Pair.instanceDraw, Twin.fixed, bind_assoc, pure_bind]
  unfold LearningWithErrors.realExperiment at hr
  unfold LearningWithErrors.randomExperiment at hu
  unfold double delta score
  rw [probOutput_congr rfl (hr.trans he), probOutput_congr rfl hu,
    BlockBinary.probOutput_bind_uniform_fintype_toReal,
    BlockBinary.probOutput_bind_uniform_fintype_toReal]
  change (∑ s, score (Twin.fixed χ (M+M) s) (check g p D v s)) / _ -
    (∑ b : Bits (n-d), score ($ᵗ BatchTranscript (ZMod q) n (M+M))
      (check g p D v (join (Prefix.splitAt h) Bool (fun _ ↦ false,b)))) / _ = _
  rw [← Fintype.expect_eq_sum_div_card, ← Fintype.expect_eq_sum_div_card]
  have hz (s : Bits n) : score ($ᵗ BatchTranscript (ZMod q) n (M+M))
      (check g p D v s) = 1/2 := Square.check_uniform _
  simp_rw [hz, conditional]
  rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
    Finset.expect_const Finset.univ_nonempty, add_sub_cancel_left]

def pick (v : Fin n) : Prefix.Test q d (M+M) :=
  if d ≤ v.val then double g p D h v else fun _ ↦ pure false

def pooled [NeZero n] := Color.mix (pick g p D h)

theorem individual [NeZero n] (v : Fin n) (hv : d ≤ v.val) :
    (𝔼 s, (change g p D χ s v)^2 / 16) ≤ (n:ℝ) *
      LearningWithErrors.realAdvantage (binary d (M+M) χ) (pooled g p D h) := by
  have hn (u : Fin n) : 0 ≤ delta L I (pick g p D h u) := by
    by_cases hu : d ≤ u.val
    · rw [pick, ite_eq_left hu, squared g p D χ h u hu]
      exact Finset.expect_nonneg fun _ _ ↦ by positivity
    simp [pick, hu, delta, score]
  rw [advantage_eq_boolDistAdvantage]
  change _ ≤ _ * |delta L I (pooled g p D h)|
  rw [pooled, Color.mix_delta, abs_of_nonneg (Finset.expect_nonneg fun u _ ↦ hn u)]
  conv_rhs => rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n)]
  have he := Finset.single_le_sum (s := Finset.univ) (fun u _ ↦ hn u) (Finset.mem_univ v)
  conv_lhs at he => rw [pick, ite_eq_left hv, squared g p D χ h v hv]
  exact he

variable (R rounds : ℕ)
local notation "U" => UniformInterval.draw q R
local notation "W" => UniformInterval.sample q R rounds

theorem approximation (s : Bits n) (v : Fin n) :
    |success g p D W s v - 1/2 - change g p D W s v| ≤
      3 * ((M:ℝ) * (1/2:ℝ)^rounds) := by
  have a := score_distance R rounds s (partialTest g p D v.val s)
  have b := score_distance R rounds s (partialTest g p D (v.val+1) s)
  have c := success_distance g p D R rounds s v
  rw [score_eq, score_eq, abs_le] at a b
  rw [abs_le] at c ⊢
  unfold change
  have he := step g p D R s v
  constructor <;> linarith

theorem later [NeZero n] (v : Fin n) (hv : d ≤ v.val) :
    (𝔼 s, (success g p D W s v - 1/2)^2) ≤
      32 * ((n:ℝ) * LearningWithErrors.realAdvantage (binary d (M+M) W) (pooled g p D h)) +
        18 * ((M:ℝ) * (1/2:ℝ)^rounds)^2 := by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left
    (individual g p D W h v hv) (by norm_num : (0:ℝ) ≤ 32)) le_rfl)
  rw [Finset.mul_expect, ← Finset.expect_const (s := Finset.univ (α := Bits n))
    Finset.univ_nonempty (18 * ((M:ℝ) * (1/2:ℝ)^rounds)^2), ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  have he := approximation g p D R rounds s v
  generalize success g p D W s v = a, change g p D W s v = b,
    (M:ℝ) * (1/2:ℝ)^rounds = e at *
  have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hs
  nlinarith [sq_nonneg (a - 1/2 - 2*b)]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original.PrefixGame
