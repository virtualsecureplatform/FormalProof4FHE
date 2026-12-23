import FormalProof4FHE.LWE.GSWOneCircularWeightedProjection
import FormalProof4FHE.LWE.GSWOneCircularTangentConditional

/-! # Two binary LWE batches bound response energy at uniform short vectors -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask.Extract.Energy
open Recycle Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Retain (Bits Layout hidden)
open Extract.Internal (pad observer)
open GSWSelfKey Extrapolate
open FormalProof4FHE.BlockBinary (matrixErrorSampler)

variable {q n d m : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (Z : ProbComp (Errors q n m))
  (K : Test q n m) (C : Seed q n d) (w : Vec q (n+n.choose 2))
local notation "HMat" => Matrix (Fin d) (Fin m) (ZMod q)
local notation "Raw" => BatchTranscript (ZMod q) d m

def shifted (g : Vec q d) (X : Raw) := do
  let E ← Z
  K (C * X.1 + E, X.2 + g ᵥ* X.1 + w ᵥ* E)

def draw (z : Vec q d) := do
  let H ← $ᵗ HMat
  let e ← ProbComp.sampleIID m χ
  let E ← Z
  K (C * H + E, z ᵥ* H + w ᵥ* E + e)

def random := do
  let H ← $ᵗ HMat
  let y ← $ᵗ Vec q m
  finish Z K C H y

noncomputable def bias (z : Vec q d) :=
  Pr[= true | draw χ Z K C w z].toReal - Pr[= true | random Z K C].toReal

theorem real_law (s : Bits d) (g : Vec q d) :
    Tangent.Twin.fixed χ m s >>= shifted Z K C w g =
      draw χ Z K C w (g + binaryEmbed s) := by
  simp only [Tangent.Twin.fixed, shifted, draw, bind_assoc, pure_bind, add_vecMul]
  congr 1
  funext H
  congr 1
  funext e
  congr 1
  funext E
  congr 2
  abel

theorem random_law (g : Vec q d) :
    evalDist (($ᵗ Raw) >>= shifted Z K C w g) = evalDist (random Z K C) := by
  rw [FreeMask.separate]
  unfold random finish shifted
  refine evalDist_bind_congr' _ fun H ↦ ?_
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun E ↦ ?_
  simp only [add_assoc]
  exact evalDist_bind_bijective_uniform_cross _
    (AddGroup.addRight_bijective (g ᵥ* H + w ᵥ* E)) (fun y ↦ K (C * H + E,y))

theorem signed (s : Bits d) (g : Vec q d) :
    delta (Tangent.Twin.fixed χ m s) ($ᵗ Raw) (shifted Z K C w g) =
      bias χ Z K C w (g + binaryEmbed s) := by
  unfold delta score bias
  rw [real_law, probOutput_congr rfl (random_law Z K C w g)]

def paired := Color.mix fun g ↦ Tangent.Twin.check (shifted Z K C w g)

theorem conditional :
    delta (LearningWithErrors.distr (binary d (m+m) χ))
      (LearningWithErrors.uniformDistr (binary d (m+m) χ)) (paired Z K C w) =
        (𝔼 z, bias χ Z K C w z ^ 2) / 4 := by
  rw [paired, Color.mix_delta]
  simp_rw [Tangent.Twin.conditional_square, signed]
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have he (s : Bits d) :
      ∑ g, bias χ Z K C w (g + binaryEmbed s) ^ 2 = ∑ z, bias χ Z K C w z ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight (binaryEmbed (R := ZMod q) s)) _ _ fun _ ↦ rfl
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card (Bits d) : ℝ) ≠ 0 := by positivity
  field_simp

variable {ι : Type} [Fintype ι] [SampleableType ι] (G : ι → Vec q (n+n.choose 2))
def test (d : ℕ) :=
  Color.mix fun C : Seed q n d ↦ Color.mix fun i ↦ paired Z K C (G i)

theorem energy (d : ℕ) :
    (𝔼 C : Seed q n d, 𝔼 i, 𝔼 z, bias χ Z K C (G i) z ^ 2) =
      4 * LearningWithErrors.realAdvantage (binary d (m+m) χ) (test Z K G d) := by
  rw [advantage_eq_boolDistAdvantage]
  change _ = 4 * |delta _ _ (test Z K G d)|
  simp only [test, Color.mix_delta, conditional]
  rw [abs_of_nonneg (Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦
    div_nonneg (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num))]
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div]
  ring

section Family
variable (O : ∀ k, ViewObserver k) (L : ∀ k, Layout k) (k : ℕ)
local notation "D" => dimension k
local notation "Q" => modulus k
local notation "R" => Nat.choose (dimension k) 2
local notation "S" => Bits (hidden k)
local notation "M" => Seed Q D (size k)
local notation "V" => Vec Q (size k)
local notation "ZZ" => matrixErrorSampler (dimension k + R) R (narrow k)
local notation "Wide" => MixedBasis.floodCost k

noncomputable def baseline (C : M) := Pr[= true | random ZZ (observer O L k) C].toReal
noncomputable def centered (C : M) (z : V) (t : S) :=
  Projection.response O L k C z t - baseline O L k C
noncomputable def cost := LearningWithErrors.realAdvantage (binary (size k) (R+R) (narrow k))
  (test ZZ (observer O L k) (Copy.offset (cutoff k) (L k)) (size k))
noncomputable def power := 𝔼 C : M, 𝔼 t : S, 𝔼 z : V, centered O L k C z t ^ 2

theorem close (hk : 29 ≤ k) (C : M) (t : S) (z : V) :
    tvDist (draw (narrow k) ZZ (observer O L k) C (Copy.offset (cutoff k) (L k) t) z)
      (Projection.query O L k C z t) ≤ Wide := by
  simp only [draw, Projection.query, Copy.offset_eq]
  apply tvDist_bind_left_le_const'
  intro H
  unfold tvDist
  conv_lhs => arg 2; rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    (ProbComp.sampleIID R (narrow k)) (by simp)]
  apply tvDist_bind_left_le_const
  intro e he
  apply tvDist_bind_left_le_const'
  intro E
  exact Stability.observer_shift k O L hk _ _ e (Pairs.small_error k e he)

private theorem unit (X : ProbComp Bool) : Pr[= true | X].toReal ≤ 1 := by
  have h : Pr[= true | X].toReal ≤ (1:ℝ≥0∞).toReal :=
    ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  simpa using h

private theorem square (X Y B : ProbComp Bool) {r : ℝ} (h : tvDist X Y ≤ r) :
    (Pr[= true | Y].toReal - Pr[= true | B].toReal)^2 ≤
      (Pr[= true | X].toReal - Pr[= true | B].toReal)^2 + 2*r := by
  have hd : |Pr[= true | X].toReal - Pr[= true | Y].toReal| ≤ r :=
    (abs_probOutput_toReal_sub_le_tvDist _ _).trans h
  have ha : |Pr[= true | X].toReal + Pr[= true | Y].toReal - 2*Pr[= true | B].toReal| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [unit X, unit Y, unit B, ENNReal.toReal_nonneg
      (a := Pr[= true | X]), ENNReal.toReal_nonneg (a := Pr[= true | Y]),
      ENNReal.toReal_nonneg (a := Pr[= true | B])]
  have hh := mul_le_mul hd ha (abs_nonneg _) ((abs_nonneg _).trans hd)
  rw [← abs_mul, abs_le] at hh
  linarith

theorem bound (hk : 29 ≤ k) : power O L k ≤ 4 * cost O L k + 2 * Wide := by
  unfold cost
  rw [← energy]
  have add {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) :
      (𝔼 i, f i) + 2 * Wide = 𝔼 i, (f i + 2 * Wide) := by
    rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
  simp only [power, add]
  refine Finset.expect_le_expect fun C _ ↦ Finset.expect_le_expect fun t _ ↦
    Finset.expect_le_expect fun z _ ↦ ?_
  exact square _ _ _ (close O L k hk C t z)

theorem negligible_power (hc : negligible (fun k ↦ ENNReal.ofReal (cost O L k))) :
    negligible (fun k ↦ ENNReal.ofReal (power O L k)) := by
  have h := negligible_ofReal_add hc hc
  have hw := MixedBasis.flood_negligible
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (negligible_ofReal_add h h)
    (negligible_ofReal_add hw hw))
  filter_upwards [Filter.eventually_ge_atTop 29] with i hi
  exact ENNReal.ofReal_le_ofReal (by linarith [bound O L i hi])

end Family
end FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask.Extract.Energy
