import FormalProof4FHE.LWE.GSWOneCircularCoreFamily
import FormalProof4FHE.Probability.BinaryGuessCheck

/-! # Predicting one bit after erasing all products incident to it -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Star
open GSWSelfKey GSWSampling Restriction GSWStoredSecurityView

variable {q d n : ℕ} [NeZero q] (e : Fin d ⊕ Fin 1 ≃ Fin n)
  (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q)) (D : Observer g n p)

local notation "M" => errorCount g n p
local notation "V" => (Fin M → ZMod q)
local notation "X" => (Masks q d M × V × V)

def offset {m : ℕ} (c : Bool) (B : Fin m → ZMod q) : Fin m → ZMod q := if c then B else 0

/-- The context keeps the full linear phase. Only products between the other
coordinates occur in the additional signal. -/
def sourceWith {m : ℕ} (F : (Fin d → Bool) → Fin m → ZMod q) :
    ProbComp (Bool × Masks q d m × (Fin m → ZMod q) × (Fin m → ZMod q)) := do
  let a ← $ᵗ (Fin d → Bool)
  let A ← $ᵗ Masks q d m
  let f ← ProbComp.sampleIID m χ
  let b ← $ᵗ (Fin 1 → Bool)
  let B ← $ᵗ (Fin m → ZMod q)
  let z := vecMul (binaryEmbed a) A + F a + f
  return (b 0, A, z + offset (b 0) B, B)

def source := sourceWith χ (internal e g p)

theorem body (a : Fin d → Bool) (A : Masks q d M) (f : V) (b : Fin 1 → Bool) (B : V) :
    vecMul (binaryEmbed a) A + internal e g p a + f + offset (b 0) B =
      vecMul (binaryEmbed (join e Bool (a,b))) (masks e (A,Matrix.of (fun _ ↦ B))) +
        internal e g p a + f := by
  have h : vecMul (binaryEmbed b) (Matrix.of (fun _ ↦ B)) = offset (b 0) B := by
    funext j
    unfold vecMul dotProduct
    rw [Fintype.sum_unique]
    cases hb : b 0 <;> simp [binaryEmbed, offset, hb]
  rw [joined e a b A (Matrix.of (fun _ ↦ B)), h]
  abel

/-- Restore the guessed coordinate using a fresh mask for all rows together. -/
def check (c : Bool) (x : X) : ProbComp Bool := do
  let R ← $ᵗ Masks q 1 M
  liftObserver g n p D (extend e g p (fun _ ↦ c) R
    (x.1, x.2.1 - offset c x.2.2))

variable (F : (Fin d → Bool) → Fin (errorCount g n p) → ZMod q)

theorem correctWith :
    evalDist (BinaryGuessCheck.correctCheck (sourceWith χ F) (check e g p D)) =
      evalDist (game e g p χ D F) := by
  simp only [BinaryGuessCheck.correctCheck, sourceWith, check, game, reduce, bind_assoc,
    pure_bind, add_sub_cancel_right]
  refine evalDist_bind_congr' _ fun a ↦ evalDist_bind_congr' _ fun A ↦
    evalDist_bind_congr' _ fun f ↦ evalDist_bind_congr' _ fun b ↦ ?_
  rw [show (fun _ : Fin 1 ↦ b 0) = b by funext i; rw [Fin.eq_zero i]]
  exact SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp) _

theorem correct :
    evalDist (BinaryGuessCheck.correctCheck (source e g p χ) (check e g p D)) =
      evalDist (real g n p χ >>= D) :=
  (correctWith e g p χ D (internal e g p)).trans (full e g p χ D)

def flip : Equiv.Perm (Fin 1 → Bool) where
  toFun b i := !(b i)
  invFun b i := !(b i)
  left_inv b := by simp
  right_inv b := by simp

theorem decoy (z : V) (c : Bool) (K : V → ProbComp Bool) :
    evalDist (($ᵗ V) >>= fun B ↦ K (z + offset c B - offset (!c) B)) =
      evalDist (($ᵗ V) >>= K) := by
  cases c <;> simp only [offset, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, add_zero, sub_zero]
  · exact evalDist_bind_bijective_uniform_cross (Equiv.subLeft z) (Equiv.subLeft z).bijective K
  · exact evalDist_bind_bijective_uniform_cross (Equiv.addLeft z) (Equiv.addLeft z).bijective K

theorem wrong :
    evalDist (BinaryGuessCheck.wrongCheck (sourceWith χ F) (check e g p D)) =
      evalDist (ideal g n p >>= D) := by
  refine Eq.trans ?_ (Core.uniform_law e g p D)
  conv_rhs => rw [← split_draw (Equiv.refl (BatchTranscript (ZMod q) d M))]
  simp only [BinaryGuessCheck.wrongCheck, sourceWith, check, bind_assoc, pure_bind, Equiv.refl_apply]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ (Fin d → Bool)) (by simp)]
  refine evalDist_bind_congr' _ fun a ↦ evalDist_bind_congr' _ fun A ↦ ?_
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    (ProbComp.sampleIID M χ) (by simp)]
  refine evalDist_bind_congr' _ fun f ↦ ?_
  unfold reduce
  conv_rhs => rw [evalDist_bind_bind_swap]
  refine Eq.trans ?_ (evalDist_bind_bijective_uniform_cross flip flip.bijective _)
  refine evalDist_bind_congr' _ fun b ↦ ?_
  rw [show (fun _ : Fin 1 ↦ !(b 0)) = flip b by funext i; rw [Fin.eq_zero i]; rfl]
  exact decoy g p _ (b 0) (fun y ↦ ($ᵗ Masks q 1 M) >>= fun R ↦
    liftObserver g n p D (extend e g p (flip b) R (A,y)))

noncomputable def biasWith : ℝ :=
  |(Pr[= true | BinaryGuessCheck.game (sourceWith χ F) true (check e g p D)]).toReal - 1/2|

theorem twice_with :
    2 * biasWith e g p χ D F =
      (game e g p χ D F).boolDistAdvantage (ideal g n p >>= D) := by
  unfold biasWith ProbComp.boolDistAdvantage
  rw [BinaryGuessCheck.successProbability_true, probOutput_congr rfl (correctWith e g p χ D F),
    probOutput_congr rfl (wrong e g p χ D F)]
  rw [show (2 : ℝ) = |2| by norm_num, ← abs_mul]
  congr 1
  norm_num
  ring

noncomputable def bias := biasWith e g p χ D (internal e g p)

theorem twice_bias :
    2 * bias e g p χ D = (real g n p χ >>= D).boolDistAdvantage (ideal g n p >>= D) := by
  unfold bias
  rw [twice_with]
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (full e g p χ D)]

/-- The same tester with all residual products removed has exactly the
ordinary binary LWE advantage at dimension d, divided by two. -/
theorem linear :
    2 * biasWith e g p χ D 0 =
      LearningWithErrors.realAdvantage (binary d M χ) (reduce e g p D) := by
  rw [twice_with, advantage_eq_boolDistAdvantage]
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (erased e g p χ D),
    probOutput_congr rfl (Restriction.uniform e g p χ D)]

theorem comparison :
    |advantage g n p χ D - 2 * bias e g p χ D| ≤
      LearningWithErrors.realAdvantage (binary n M χ) (liftObserver g n p D) := by
  rw [twice_bias, ← zero_advantage]
  unfold advantage ProbComp.boolDistAdvantage
  exact (abs_abs_sub_abs_le _ _).trans (by rw [sub_sub_sub_cancel_left, abs_sub_comm])

/-- Choose the erased coordinate without a hybrid over positions. -/
def atIndex (i : Fin n) : Fin (n - 1) ⊕ Fin 1 ≃ Fin n :=
  let E := finSumFinEquiv.trans (finCongr (show n - 1 + 1 = n by have := i.isLt; omega))
  E.trans (Equiv.swap (E (.inr 0)) i)

theorem selected (i : Fin n) : atIndex i (.inr 0) = i := by
  simp [atIndex]

omit [NeZero q] in
theorem omitted (i : Fin n) (a : Fin (n-1) → Bool) :
    Restriction.hidden (q := q) (atIndex i) a i = 0 := by
  have h := (atIndex i).symm_apply_apply (.inr 0)
  rw [selected] at h
  simp [Restriction.hidden, join, h]

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable (i : ∀ k, Fin (dimension k)) (O : ∀ k, ViewObserver k)

noncomputable def bitBias (k : ℕ) :=
  bias (atIndex (i k)) (native k) (publicSamples k) (fresh k) (O k)

theorem circular_iff_bit
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost O k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (O k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (bitBias i O k)) := by
  have hw := wide_negligible (r := dimension)
    (fun k ↦ liftObserver (native k) (dimension k) (publicSamples k) (O k)) hz
  have h : negligible (fun k ↦ ENNReal.ofReal
      |SingleScale.fullGap O k - 2 * bitBias i O k|) := by
    refine negligible_of_le ?_ hw
    intro k
    exact ENNReal.ofReal_le_ofReal (comparison (atIndex (i k)) (native k)
      (publicSamples k) (fresh k) (O k))
  change negligible (fun k ↦ ENNReal.ofReal (SingleScale.fullGap O k)) ↔ _
  constructor
  · intro hf
    refine negligible_of_le ?_ (negligible_ofReal_add hf h)
    intro k
    have hp : 0 ≤ bitBias i O k := abs_nonneg _
    exact ENNReal.ofReal_le_ofReal (by
      linarith [neg_le_abs (SingleScale.fullGap O k - 2 * bitBias i O k)])
  · intro hb
    refine negligible_of_le ?_ (negligible_ofReal_add (negligible_ofReal_add hb hb) h)
    intro k
    exact ENNReal.ofReal_le_ofReal (by
      linarith [le_abs_self (SingleScale.fullGap O k - 2 * bitBias i O k)])

end FormalProof4FHE.LWE.GSWOneCircular.Star
