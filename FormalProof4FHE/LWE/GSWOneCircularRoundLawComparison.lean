import FormalProof4FHE.LWE.GSWOneCircularDigitRoundRemainder

/-! # Randomized modulus switching to a fresh smaller-modulus LWE batch -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RoundLaw
open OracleComp Matrix Finset
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters BoundedMoment TFHE.NoiseBounds
open HelperEntropy (high)
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix.Roll.Wet (swap)
open DigitRound (roundTable tally encrypt chop jitter residue)

/-! ## An independent rounded error in each column -/

section
variable {n m q u v : ℕ} [NeZero q] [NeZero u] [NeZero v]
local notation "M" => Matrix (Fin n) (Fin m)
local notation "R" => ZMod q
local notation "U" => ZMod u
local notation "V" => ZMod v
local notation "Y" => Fin m → ZMod q
local notation "Z" => Fin m → ZMod v
local notation "Small" => BatchTranscript (ZMod v) n m
local notation "Coin" => Fin (2*u+1)
local notation "Row" => Fin n → ZMod u
local notation "err" => DigitRound.error n u v
local notation "tape" => ProbComp.sampleIID m (UniformInterval.draw q u)

theorem independent (F : Z → ℝ) :
    expectation (ProbComp.sampleIID m err) F =
      𝔼 C : M U, 𝔼 a : Fin m → Coin, F (fun j ↦ residue v (fun i ↦ C i j) (a j)) := by
  let pick := fun (_ : Fin m) (x : Row) ↦ residue v x <$> ($ᵗ Coin)
  have hp := FiniteProduct.evalDist_presample_fin_mOfFn m (fun _ ↦ $ᵗ Row) pick
  change evalDist ((ProbComp.sampleIID m ($ᵗ Row)) >>= _) = evalDist (ProbComp.sampleIID m err) at hp
  rw [← expectation_congr_evalDist hp,SeedTransform.bind,
    expectation_congr_evalDist (FiniteProduct.evalDist_sampleIID_uniform _),
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  refine Fintype.expect_equiv Recycle.rows _ _ fun C ↦ ?_
  have he := FiniteProduct.map_fin_mOfFn m (fun _ ↦ $ᵗ Coin) (fun i ↦ residue v (C i))
  unfold pick
  rw [← he,expectation_map]
  change expectation (ProbComp.sampleIID m ($ᵗ Coin)) _ = _
  rw [expectation_congr_evalDist (FiniteProduct.evalDist_sampleIID_uniform _),
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rfl

theorem jittered (hq : q = u*v) (F : Z → ℝ) :
    (𝔼 C : M U, expectation tape fun γ ↦ F (chop u v ∘ (tally q C + jitter n u γ))) =
      expectation (ProbComp.sampleIID m err) F := by
  rw [independent]
  refine Finset.expect_congr rfl fun C _ ↦ ?_
  have he := FiniteProduct.map_fin_mOfFn_const m ($ᵗ Coin) (UniformInterval.value q u)
  unfold ProbComp.sampleIID UniformInterval.draw
  rw [← he,expectation_map]
  change expectation (ProbComp.sampleIID m ($ᵗ Coin)) _ = _
  rw [expectation_congr_evalDist (FiniteProduct.evalDist_sampleIID_uniform _),
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  refine Finset.expect_congr rfl fun a _ ↦ ?_
  exact congrArg F (DigitRound.residue_at hq C a)

theorem reverse {α β : Type} [Fintype α] [Fintype β] [SampleableType β] [Nonempty β]
    (μ : ProbComp α) (F : α → β → ℝ) :
    (expectation μ fun x ↦ 𝔼 y, F x y) = 𝔼 y, expectation μ fun x ↦ F x y := by
  simpa only [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
    using swap μ ($ᵗ β) F

def fresh (s : Bits n) (z : Z) (u : ℕ) [NeZero u] : ProbComp Small := do
  let A ← $ᵗ (M V)
  let e ← ProbComp.sampleIID m (DigitRound.error n u v)
  return encrypt s (z + e) A

theorem clean (hq : q = u*v) (s : Bits n) (z : Z) (F : Small → ℝ) :
    (expectation tape fun γ ↦ 𝔼 B : M U, 𝔼 A : M R,
      F (roundTable v B (jitter n u γ) (encrypt s (high hq ∘ z) A))) =
    expectation (fresh s z u) F := by
  have he (γ : Y) :=
    DigitRound.uniform hq s z 0 (jitter n u γ) F
  simp only [add_zero,zero_add] at he
  simp only [he,fresh,SeedTransform.bind,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  conv_lhs =>
    arg 2
    ext γ
    rw [Finset.expect_comm]
  rw [reverse]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  rw [reverse]
  exact jittered hq (fun e ↦ F (encrypt s (z+e) A))

end

/-! ## Removing bounded incoming errors by shifting independent interval offsets -/

section
variable {n m q u v : ℕ} [NeZero q] [NeZero u] [NeZero v]
local notation "M" => Matrix (Fin n) (Fin m)
local notation "R" => ZMod q
local notation "U" => ZMod u
local notation "Y" => Fin m → ZMod q
local notation "Z" => Fin m → ZMod v
local notation "Small" => BatchTranscript (ZMod v) n m
local notation "mag" => LatticeCrypto.centeredRepr
local notation "ξ" => UniformInterval.draw q u
local notation "tape" => ProbComp.sampleIID m (UniformInterval.draw q u)

noncomputable def price (m u M₀ : ℕ) := 2*(m:ℝ)*((M₀:ℝ)/(2*u+1))

omit [NeZero u] in
theorem shifted (f : Y) (M₀ : ℕ) (hf : ∀ i, (mag (f i)).natAbs ≤ M₀)
    (K : Y → ℝ) (hk : ∀ γ, |K γ| ≤ 1) :
    (expectation tape fun γ ↦ K (f+γ)) ≤ expectation tape K + price m u M₀ := by
  have ht : tvDist ((fun γ ↦ f + γ) <$> tape) tape ≤
      (m:ℝ)*((M₀:ℝ)/(2*u+1)) := by
    refine (FiniteProduct.tvDist_add_fin_mOfFn_le_sum m ξ f).trans ?_
    have he (i : Fin m) :
        FiniteProduct.addShiftDistance ξ (f i) ≤ (M₀:ℝ) / (2*u+1) := by
      refine (UniformInterval.shift_le_centered _ _ _).trans ?_
      gcongr
      exact hf i
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s := univ) fun i _ ↦ he i
  have hs := abs_expectation_sub_le_two_mul_bound_mul_tvDist
    ((fun γ ↦ f + γ) <$> tape) tape K 1 hk
  rw [expectation_map,mul_one] at hs
  rw [price,mul_assoc,← sub_le_iff_le_add']
  exact (abs_le.mp hs).2.trans (mul_le_mul_of_nonneg_left ht (by norm_num))

omit [NeZero q] [NeZero u] [NeZero v] in
theorem combine (s : Bits n) (B : M U) (A : M R) (z f γ : Y) :
    roundTable v B (jitter n u γ) (encrypt s (z + f) A) =
      roundTable v B (jitter n u (f+γ)) (encrypt s z A) := by
  refine Prod.ext rfl ?_
  unfold roundTable
  dsimp only [encrypt]
  congr 1
  funext j
  simp only [Pi.add_apply,jitter]
  abel

theorem fixed (hq : q = u*v) (s : Bits n) (z : Z)
    (f : Y) (M₀ : ℕ) (hf : ∀ i, (mag (f i)).natAbs ≤ M₀)
    (F : Small → ℝ) (hF : ∀ X, |F X| ≤ 1) :
    (expectation tape fun γ ↦ 𝔼 B : M U, 𝔼 A : M R,
      F (roundTable v B (jitter n u γ) (encrypt s (high hq ∘ z + f) A))) ≤
    expectation (fresh s z u) F + price m u M₀ := by
  rw [← clean hq]
  simp only [combine]
  apply shifted f M₀ hf
  intro γ
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun _ _ ↦ ?_)
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun _ _ ↦ hF _)

end

/-! ## A uniform error bound for every short input error law -/

section
variable {n m q u v : ℕ} [NeZero q] [NeZero u] [NeZero v]
local notation "M" => Matrix (Fin n) (Fin m)
local notation "R" => ZMod q
local notation "Y" => Fin m → ZMod q
local notation "Z" => Fin m → ZMod v
local notation "Big" => BatchTranscript (ZMod q) n m
local notation "Small" => BatchTranscript (ZMod v) n m
local notation "mag" => LatticeCrypto.centeredRepr

def ordinary (s : Bits n) (z : Y) (μ : ProbComp (Fin m → R)) : ProbComp Big := do
  let A ← $ᵗ (M R)
  let f ← μ
  return encrypt s (z + f) A

def coins (q u n m : ℕ) [NeZero q] [NeZero u] :
    ProbComp ((Fin m → ZMod q) × Matrix (Fin n) (Fin m) (ZMod u)) := do
  let γ ← ProbComp.sampleIID m (UniformInterval.draw q u)
  let B ← $ᵗ Matrix (Fin n) (Fin m) (ZMod u)
  return (γ,B)

theorem compare (hq : q = u*v) (s : Bits n) (z : Z)
    (μ : ProbComp (Fin m → R)) (M₀ : ℕ)
    (hf : ∀ f ∈ support μ, ∀ i, (mag (f i)).natAbs ≤ M₀)
    (F : Small → ℝ) (hF : ∀ X, |F X| ≤ 1) :
    (expectation (coins q u n m) fun T ↦ expectation (ordinary s (high hq ∘ z) μ)
      fun X ↦ F (roundTable v T.2 (jitter n u T.1) X)) ≤
    expectation (fresh s z u) F + price m u M₀ := by
  simp only [coins,ordinary,SeedTransform.bind,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  conv_lhs =>
    arg 2
    ext γ
    arg 2
    ext B
    rw [← reverse]
  conv_lhs =>
    arg 2
    ext γ
    rw [← reverse]
  rw [swap,← expectation_const μ (expectation (fresh s z u) F + price m u M₀)]
  exact Mini.Remix.Roll.Wet.supported μ (fun f h ↦ fixed hq s z f M₀ (hf f h) F hF)

end

end FormalProof4FHE.LWE.GSWOneCircular.RoundLaw
