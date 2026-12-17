import FormalProof4FHE.LWE.GSWOneCircularMaskPoolFamily

/-! # Orthogonality of the simulated and remaining pair changes -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Block.Pool
open Restriction Prediction GSWSampling GSWSelfKey GSWStoredSecurityView GSWMixedStoredView PairRank

variable {q d n : ℕ} [NeZero q] (e : LayoutAt d n)
  (g : GSWGadget.Parameters q) (p : ℕ) (hg : 0 < g.levels)
  (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Mat" => Masks q n M
local notation "V" => (Fin M → ZMod q)
local notation "P" => Orbit.randomize e g p hg D

noncomputable def average (F : V → ℝ) (y : V) :=
  𝔼 z : Orbit.Pivots q d, F (y + Orbit.spread e g p z)

theorem smooth_average (A : Mat) (y : V) :
    smooth g p χ P A y = average e g p (smooth g p χ D A) y := by
  have h (x : V) :
      evalDist (liftObserver g n p P (A,x)) =
      evalDist (($ᵗ Orbit.Pivots q d) >>= fun z ↦
        liftObserver g n p D (A, x + Orbit.spread e g p z)) := by
    simp only [liftObserver, Orbit.randomize, readView_storeTranscript]
    let E := Equiv.addLeft (Orbit.extract e g p hg x)
    rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
    simp only [E, Equiv.coe_addLeft, Orbit.complete, Orbit.spread_add, ← add_assoc, Orbit.restore]
  have he := evalDist_bind_congr' (ProbComp.sampleIID M χ) (fun f ↦ h (y + f))
  rw [evalDist_bind_bind_swap] at he
  unfold smooth average
  rw [probOutput_congr rfl he, BlockBinary.probOutput_bind_uniform_fintype_toReal,
    ← Fintype.expect_eq_sum_div_card]
  simp_rw [add_right_comm y _ (Orbit.spread e g p _)]

theorem invariant (F : V → ℝ) (y : V) (z : Orbit.Pivots q d) :
    average e g p F (y + Orbit.spread e g p z) = average e g p F y := by
  refine Fintype.expect_equiv (Equiv.addLeft z) _ _ fun w ↦ ?_
  simp only [Equiv.coe_addLeft, Orbit.spread_add, add_assoc]

theorem inner (F : V → ℝ) :
    (𝔼 y, F y * average e g p F y) = 𝔼 y, (average e g p F y)^2 := by
  have h (z : Orbit.Pivots q d) :
      (𝔼 y, F y * average e g p F y) =
        𝔼 y, F (y + Orbit.spread e g p z) * average e g p F y := by
    symm
    refine Fintype.expect_equiv (Equiv.addRight (Orbit.spread e g p z)) _ _ fun y ↦ ?_
    rw [Equiv.coe_addRight, invariant]
  calc
    _ = 𝔼 z, 𝔼 y, F (y + Orbit.spread e g p z) * average e g p F y := by
      simp_rw [← h]
      simp
    _ = _ := by
      rw [Finset.expect_comm]
      simp only [← Finset.expect_mul, sq, average]

variable (f : LayoutAt d n) (u : Triangle.Index d)
local notation "H" => step f g p u
local notation "R" => residual e g p hg D

noncomputable def diff (A : Mat) (x : V) :=
  smooth g p χ D A (x + H) - smooth g p χ D A x

theorem diff_average (A : Mat) (x : V) :
    diff g p χ P f u A x = average e g p (diff g p χ D f u A) x := by
  simp only [diff, smooth_average, average, Finset.expect_sub_distrib,
    add_right_comm x H]

theorem diff_residual (A : Mat) (x : V) :
    diff g p χ R f u A x =
      (diff g p χ D f u A x - average e g p (diff g p χ D f u A) x) / 2 := by
  rw [← diff_average e g p hg]
  simp only [diff, smooth_residual]
  ring

theorem energy :
    4 * size f g p χ R u + size f g p χ P u = size f g p χ D u := by
  simp only [size_eq, Finset.mul_expect, ← Finset.expect_add_distrib]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  change (𝔼 x, (4 * (diff g p χ R f u A x)^2 + (diff g p χ P f u A x)^2)) =
    𝔼 x, (diff g p χ D f u A x)^2
  let F := diff g p χ D f u A
  have h (x : V) : 4 * (diff g p χ R f u A x)^2 + (diff g p χ P f u A x)^2 =
      (F x)^2 - 2 * (F x * average e g p F x) + 2 * (average e g p F x)^2 := by
    rw [diff_residual, diff_average]
    unfold F
    ring
  simp only [h, Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect,
    inner, sub_add_cancel]
  rfl

noncomputable def project : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun F x := (F x - average e g p F x) / 2
  map_add' F G := by
    ext x
    simp only [Pi.add_apply, average, Finset.expect_add_distrib]
    ring
  map_smul' c F := by
    ext x
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, average, ← Finset.mul_expect]
    ring

theorem rank_le :
    localRank f g p χ R u ≤ localRank f g p χ D u := by
  have h : (rows f g p χ D u).map (project e g p) = rows f g p χ R u := by
    rw [rows, Submodule.map_span, ← Set.range_comp, rows]
    congr 2
    funext A x
    exact (diff_residual e g p hg χ D f u A x).symm
  unfold localRank
  rw [← h]
  exact Submodule.finrank_map_le _ _

theorem size_nonneg : 0 ≤ size f g p χ D u := by
  rw [size_eq]
  exact Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ sq_nonneg _

/-- Pair energy already accounted for by earlier simulations, in original units. -/
noncomputable def removed (hg : 0 < g.levels) (f : LayoutAt d n) (u : Triangle.Index d) :
    List (LayoutAt d n) → Observer g n p → ℝ
  | [], _ => 0
  | a :: l, F => size f g p χ (Orbit.randomize a g p hg F) u +
      4 * removed hg f u l (residual a g p hg F)

variable (l : List (LayoutAt d n))
local notation "T" => rest g p hg l D

theorem budget :
    4^l.length * size f g p χ T u + removed g p χ hg f u l D = size f g p χ D u := by
  induction l generalizing D with
  | nil => simp [rest, removed]
  | cons a l ih =>
    rw [List.length_cons, pow_succ, rest, removed]
    linear_combination 4 * ih (residual a g p hg D) + energy a g p hg χ D f u

theorem rank_rest : localRank f g p χ T u ≤ localRank f g p χ D u := by
  induction l generalizing D with
  | nil => exact le_rfl
  | cons a l ih => exact (ih _).trans (rank_le a g p hg χ D f u)

theorem loss_budget :
    (2^l.length * loss f g p χ T u)^2 +
      (localRank f g p χ D u : ℝ) * removed g p χ hg f u l D / 2^n ≤
      (loss f g p χ D u)^2 := by
  have h := size_nonneg g p χ T f u
  have h' := size_nonneg g p χ D f u
  rw [loss, loss, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    ← budget g p hg χ D f u l, ← pow_mul, mul_comm l.length, pow_mul, show (2:ℝ)^2 = 4 by norm_num]
  have hr : (localRank f g p χ T u : ℝ) ≤ localRank f g p χ D u :=
    Nat.cast_le.mpr (rank_rest g p hg χ D f u l)
  calc
    _ ≤ 4^l.length * ((localRank f g p χ D u : ℝ) * size f g p χ T u / 2^n) +
        (localRank f g p χ D u : ℝ) * removed g p χ hg f u l D / 2^n := by
      gcongr
    _ = _ := by ring

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Block.Pool
