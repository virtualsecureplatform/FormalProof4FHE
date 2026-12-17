import FormalProof4FHE.LWE.GSWOneCircularDirectRandomTrial

/-! # Complementing whole controls under the unchanged secret -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Complement
open Recycle Restriction GSWSelfKey GSWSampling Prediction Interaction Extrapolate
  GSWStoredSecurityView GSWMixedStoredView

variable {q n d : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (g : GSWGadget.Parameters q)
  (p : ℕ) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)

def mark (y : Bits n) (X : Raw) := liftObserver g n p D (X + stamp g p y)

noncomputable def gap (s : Bits n) (T : Groups n) :=
  score (Twin.fixed χ M s) (mark g p D (guessAt s T)) -
    score (Twin.fixed χ M s) (liftObserver g n p D)

noncomputable def energy (T : Groups n) := 𝔼 s, (gap χ g p D s T)^2
noncomputable def response (T : Groups n) := 𝔼 s, gap χ g p D s T

def test (y : Bits n) :=
  Twin.check (signed 0 (mark g p D y) (liftObserver g n p D))

theorem exact_score (s : Bits n) (T : Groups n) :
    score (Twin.fixed χ (M+M) s) (test g p D (guessAt s T)) =
      1/2 + (gap χ g p D s T)^2 / 16 := by
  have hu (y : Bits n) : score ($ᵗ Raw) (mark g p D y) = score ($ᵗ Raw) (liftObserver g n p D) := by
    let E := Equiv.addRight (stamp g p y)
    unfold score
    rw [probOutput_congr rfl (show evalDist (($ᵗ Raw) >>= mark g p D y) =
      evalDist (($ᵗ Raw) >>= liftObserver g n p D) from
        evalDist_bind_bijective_uniform_cross E E.bijective _)]
  rw [test, Square.check_real, delta_signed, delta, delta, hu, gap]
  ring

variable (S : Groups n)

def control (s : Bits n) :=
  Color.mix fun y : Bits n ↦ test g p D (replace S s y)

def challenge (d : ℕ) : Prefix.Test q d (M+M) :=
  if h : d ≤ S.card then Prefix.padWith (layout h) (control g p D S)
  else fun _ ↦ pure false

theorem conditional (s : Bits n) :
    score (Twin.fixed χ (M+M) s) (control g p D S s) =
      𝔼 T, (1/2 + (gap χ g p D s (S ∩ T))^2 / 16) := by
  rw [control, Square.mix_score]
  symm
  refine Fintype.expect_equiv (guessAt s) _ _ fun T ↦ ?_
  have he : replace S s (guessAt s T) = guessAt s (S ∩ T) := by
    funext i
    by_cases h : i ∈ S <;> simp [replace, guessAt, Parity.flipBy, Parity.combine, h]
  rw [he, exact_score]

theorem null (s : Bits n) :
    score ($ᵗ BatchTranscript (ZMod q) n (M+M)) (control g p D S s) = 1/2 := by
  rw [control, Square.mix_score]
  simp only [test, Square.check_uniform, Finset.expect_const Finset.univ_nonempty]

theorem identity (hs : d ≤ S.card) :
    delta (LearningWithErrors.distr (binary d (M+M) χ))
      (LearningWithErrors.uniformDistr (binary d (M+M) χ)) (challenge g p D S d) =
        Grid.thin (energy χ g p D) S / 16 := by
  have hr := Prefix.realWith (layout hs) χ (control g p D S) (by
    intro x y
    unfold control
    simp_rw [independent hs x y])
  have hu := Prefix.uniformWith (layout hs) χ (control g p D S)
  have he : evalDist (Pair.instanceDraw n (M+M) χ >>= fun x ↦ control g p D S x.1 x.2) =
      evalDist (do
        let s ← $ᵗ Bits n
        Twin.fixed χ (M+M) s >>= control g p D S s) := by
    simp only [Pair.instanceDraw, Twin.fixed, bind_assoc, pure_bind]
  unfold LearningWithErrors.realExperiment at hr
  unfold LearningWithErrors.randomExperiment at hu
  rw [challenge, dite_eq_left hs]
  unfold delta score
  rw [probOutput_congr rfl (hr.trans he), probOutput_congr rfl hu,
    BlockBinary.probOutput_bind_uniform_fintype_toReal,
    BlockBinary.probOutput_bind_uniform_fintype_toReal]
  change (∑ s, score (Twin.fixed χ (M+M) s) (control g p D S s)) / _ -
    (∑ b : Bits (n-d), score ($ᵗ BatchTranscript (ZMod q) n (M+M))
      (control g p D S (join (layout hs) Bool (fun _ ↦ false,b)))) / _ = _
  rw [← Fintype.expect_eq_sum_div_card, ← Fintype.expect_eq_sum_div_card]
  simp_rw [conditional, null]
  rw [Finset.expect_const Finset.univ_nonempty, Finset.expect_comm]
  simp only [Grid.thin, energy, Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
    add_sub_cancel_left]
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div]
  ring

variable (h : d ≤ n)

def pooled := uniformTest (fun S ↦ challenge g p D S d) d h

theorem pool_eq :
    delta (LearningWithErrors.distr (binary d (M+M) χ))
      (LearningWithErrors.uniformDistr (binary d (M+M) χ)) (pooled g p D h) =
        mean (Grid.thin (energy χ g p D)) d / 16 := by
  have hz : delta (LearningWithErrors.distr (binary d (M+M) χ))
      (LearningWithErrors.uniformDistr (binary d (M+M) χ)) (fun _ ↦ pure false) = 0 := by
    simp [delta, score]
  rw [pooled, ← sub_zero (delta _ _ _), ← hz, uniformTest_eq, mean, mean]
  conv_rhs => rw [div_right_comm, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [hz, sub_zero, identity χ g p D T (Finset.mem_powersetCard.mp hT).2.ge]

theorem middle :
    mean (energy χ g p D) (d/2) ≤
      16 * ((d:ℝ)+1) * LearningWithErrors.realAdvantage (binary d (M+M) χ) (pooled g p D h) := by
  refine (Square.central (energy χ g p D) (fun _ ↦ Finset.expect_nonneg fun _ _ ↦ sq_nonneg _)
    d h).trans ?_
  rw [advantage_eq_boolDistAdvantage]
  change _ ≤ _ * |delta _ _ (pooled g p D h)|
  rw [pool_eq]
  generalize mean (Grid.thin (energy χ g p D)) d = a
  exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_left (le_abs_self (a/16))
    (by positivity : (0:ℝ) ≤ 16 * ((d:ℝ)+1)))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Complement
