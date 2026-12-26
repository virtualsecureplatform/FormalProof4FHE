import FormalProof4FHE.LWE.GSWOneCircularHelperEntropySignal

/-! # Checking a relation on a single ordinary LWE batch -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HelperEntropy
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open BoundedMoment
open Amplify (swapE pure_flag)
open Affine.Lossy (flood)

variable {n d r m q u v : ℕ} [NeZero q] [NeZero u] [NeZero v]
local notation "M" => Matrix (Fin n) (Fin m)
local notation "R" => ZMod q
local notation "U" => ZMod u
local notation "V" => ZMod v
local notation "Hmat" => Matrix (Fin d) (Fin r) V
local notation "Xmat" => Matrix (Fin n) (Fin r) V
local notation "mag" => LatticeCrypto.centeredRepr
local notation "Table" => BatchTranscript R n m
local notation "Outcome" => Bits n → Table → Bool

/-- The relation may use a different test at every fixed secret. -/
noncomputable def score (χ : ProbComp R) (F : Outcome) :=
  expectation (Pair.instanceDraw n m χ) (fun x ↦ flag (F x.1 x.2 = true))

def driver (χ : ProbComp R) (F : Outcome) (c : M U) (h : Recycle.Coins r m)
    (X : Hmat × Xmat) : ProbComp Bool := do
  let s ← $ᵗ Bits n
  let e ← ProbComp.sampleIID m χ
  let A := expand q c h X.2
  return F s (A,binaryEmbed s ᵥ* A + e)

theorem exchange {α β : Type} [Fintype α] [Fintype β] [SampleableType β]
    (P : ProbComp α) (F : α → β → ℝ) :
    expectation P (fun x ↦ 𝔼 y, F x y) = 𝔼 y, expectation P (fun x ↦ F x y) := by
  simpa only [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
    using swapE P ($ᵗ β) F

theorem score_eq (χ : ProbComp R) (F : Outcome) :
    score χ F = 𝔼 A : M R, 𝔼 s, expectation (ProbComp.sampleIID m χ)
      (fun e ↦ flag (F s (A,binaryEmbed s ᵥ* A + e) = true)) := by
  simp only [score,Pair.instanceDraw,Span.bind_E,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [Finset.expect_comm]

omit [NeZero u] in
theorem random_score (χ : ProbComp R) (F : Outcome) (c : M U) (h : Recycle.Coins r m)
    (η : ProbComp V) :
    Pr[= true | LearningWithErrors.randomExperiment (matrixMaskProblem n d r η)
      (driver χ F c h)].toReal =
      𝔼 X : Xmat, 𝔼 s, expectation (ProbComp.sampleIID m χ) (fun e ↦
        flag (F s (expand q c h X,binaryEmbed s ᵥ* expand q c h X + e) = true)) := by
  simp only [LearningWithErrors.randomExperiment,matrixMaskProblem,
    LearningWithErrors.uniformDistr,driver,bind_assoc,expectation_pure,PartialSearch.event,pure_flag,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    Finset.expect_const Finset.univ_nonempty]

theorem random_bound (hq : q = u*v) (χ : ProbComp R) (F : Outcome) (η : ProbComp V) :
    score χ F ≤ (𝔼 c : M U, 𝔼 h : Recycle.Coins r m, Pr[= true |
      LearningWithErrors.randomExperiment (matrixMaskProblem n d r η)
        (driver χ F c h)].toReal) + Recycle.cost r m (v^n : ℕ) := by
  let G := fun (s : Bits n) (e : Fin m → R) (A : M R) ↦
    F s (A,binaryEmbed s ᵥ* A + e) = true
  have hh := Finset.expect_le_expect (s := Finset.univ) fun s _ ↦
    Span.mono_E (ProbComp.sampleIID m χ) fun e ↦ hashed (r := r) hq (G s e)
  simp only [expectation_add,expectation_const,Finset.expect_add_distrib,
    Finset.expect_const Finset.univ_nonempty,exchange] at hh
  simp only [random_score,score_eq]
  rw [Finset.expect_comm]
  conv_rhs =>
    lhs
    arg 2
    ext c
    arg 2
    ext h
    rw [Finset.expect_comm]
  conv_rhs =>
    lhs
    arg 2
    ext c
    rw [Finset.expect_comm]
  conv_rhs => lhs; rw [Finset.expect_comm]
  exact hh

/-- Upper bound when any transcript may be chosen as a function of the
short linear image. The choosing function need not be computable. -/
def ImageBound (v d : ℕ) (F : Outcome) (p : ℝ) : Prop :=
  ∀ (C : Matrix (Fin n) (Fin d) (ZMod v)) (g : (Fin d → ZMod v) → Table),
    (𝔼 s : Bits n, flag (F s (g (binaryEmbed s ᵥ* C)) = true)) ≤ p

def ideal (hq : q = u*v) (d : ℕ) (χ : ProbComp R) (η : ProbComp V)
    (F : Outcome) (c : M U) (h : Recycle.Coins r m) : ProbComp Bool := do
  let H ← $ᵗ Matrix (Fin d) (Fin r) V
  let C ← $ᵗ Matrix (Fin n) (Fin d) V
  let E ← matrixErrorSampler n r η
  let s ← $ᵗ Bits n
  let e ← ProbComp.sampleIID m χ
  return F s (expand q c h (C * H + E),compressed hq h H (binaryEmbed s ᵥ* C) + e)

omit [NeZero u] in
theorem ideal_bound (hq : q = u*v) (χ : ProbComp R) (η : ProbComp V)
    {F : Outcome} {p : ℝ} (hp : ImageBound v d F p) (c : M U) (h : Recycle.Coins r m) :
    Pr[= true | ideal hq d χ η F c h].toReal ≤ p := by
  have hm {α : Type} [Fintype α] (P : ProbComp α) {f : α → ℝ}
      (hf : ∀ x, f x ≤ p) : expectation P f ≤ p :=
    (Span.mono_E P hf).trans_eq (expectation_const P p)
  simp only [ideal,PartialSearch.event,pure_flag]
  refine hm _ fun H ↦ hm _ fun C ↦ hm _ fun E ↦ ?_
  rw [swapE]
  apply hm
  intro e
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  exact hp C (fun z ↦ (expand q c h (C * H + E),compressed hq h H z + e))

theorem to_ideal (hq : q = u*v) (d t l B : ℕ) (η : ProbComp V)
    (he : ∀ x ∈ support η, (mag x).natAbs ≤ B)
    (F : Outcome) (c : M U) (h : Recycle.Coins r m) :
    tvDist (LearningWithErrors.realExperiment (matrixMaskProblem n d r η)
      (driver (UniformInterval.sample q t l) F c h))
      (ideal hq d (UniformInterval.sample q t l) η F c h) ≤
        Reduction.loss m t l (magnitude n r u B) := by
  simp only [LearningWithErrors.realExperiment,matrixMaskProblem,LearningWithErrors.distr,
    ideal,bind_assoc]
  apply tvDist_bind_left_le_const'
  intro H
  apply tvDist_bind_left_le_const'
  intro C
  apply tvDist_bind_left_le_const
  intro E hE
  change tvDist (driver (UniformInterval.sample q t l) F c h (H,C * H + E)) _ ≤ _
  dsimp only [driver]
  have hb (i : Fin n) (j : Fin r) : (mag (E i j)).natAbs ≤ B := by
    unfold matrixErrorSampler at hE
    rw [support_map] at hE
    obtain ⟨x,hx,rfl⟩ := hE
    exact he _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ _
      (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ x hx i) j)
  apply tvDist_bind_left_le_const'
  intro s
  rw [factor hq]
  exact flood t l _ _ _ (perturb_bound hq c h E B hb s)
    (fun b ↦ pure (F s (expand q c h (C * H + E),b)))

noncomputable def benchmark (hq : q = u*v) (d r : ℕ) (χ : ProbComp R) (η : ProbComp V)
    (F : Outcome) : ℝ :=
  𝔼 c : M U, 𝔼 h : Recycle.Coins r m, Pr[= true | ideal hq d χ η F c h].toReal

variable [NeZero n]

def rowTest (d : ℕ) (χ : ProbComp R) (η : ProbComp V)
    (F : Outcome) (c : M U) (h : Recycle.Coins r m) :=
  Triangle.FreeMask.Extract.shift (randomRowHybridReduction n d r η (driver χ F c h))

/-- The computational term is ordinary binary LWE, once per target mask row. -/
theorem finite_average (hq : q = u*v) (t l B : ℕ) (η : ProbComp V)
    (he : ∀ x ∈ support η, (mag x).natAbs ≤ B)
    {F : Outcome} {δ : ℝ}
    (hd : ∀ (c : M U) (h : Recycle.Coins r m),
      LearningWithErrors.realAdvantage (binary d r η)
        (rowTest d (UniformInterval.sample q t l) η F c h) ≤ δ) :
    score (UniformInterval.sample q t l) F ≤
      benchmark hq d r (UniformInterval.sample q t l) η F +
        Reduction.loss m t l (magnitude n r u B) + n * δ +
        Recycle.cost r m (v^n : ℕ) := by
  refine (random_bound (r := r) (d := d) hq _ F η).trans (add_le_add ?_ le_rfl)
  have add {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) (a : ℝ) :
      (𝔼 x, f x) + a = 𝔼 x, (f x + a) := by
    rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  simp only [benchmark,add]
  refine Finset.expect_le_expect fun c _ ↦ Finset.expect_le_expect fun h _ ↦ ?_
  let χ := UniformInterval.sample q t l
  have hreal := (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    (to_ideal hq d t l B η he F c h)
  have hc : LearningWithErrors.realAdvantage (matrixMaskProblem n d r η)
      (driver χ F c h) ≤ n * δ := by
    rw [matrixMask_advantage_eq_card_mul_randomRowLWE,Triangle.FreeMask.Extract.binary_cost]
    exact mul_le_mul_of_nonneg_left (hd c h) (Nat.cast_nonneg _)
  rw [advantage_eq_boolDistAdvantage,ProbComp.boolDistAdvantage] at hc
  dsimp only [χ] at hc
  linarith only [(abs_le.mp hreal).2,(abs_le.mp hc).1]

end FormalProof4FHE.LWE.GSWOneCircular.HelperEntropy
