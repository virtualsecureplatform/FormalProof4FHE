import FormalProof4FHE.LWE.GSWOneCircularHintRankVolume

/-! # The matrix of conditional errors with independent secret and hint indices -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HintRank
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)
open IntervalTriangle (Table)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FirstMask (draw)
open Sketch (accept)

open PairSyndrome (tag hint other atCoins)
open HintBatches (SmallAt trueError fair)

open Module Submodule

/-! ## A rank bound for arbitrary joint tests of the two affine tables -/

section
variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "Both" => Bits (Nat.choose (aux k) 2) → Table k → Table k → ProbComp Bool
local notation "cost" a:arg δ:arg => NativeSpread.SmallCost (modulus (FreeSet.index k)) (aux k) (count k)
  (width (FreeSet.index k)) a (narrow (FreeSet.index k)) δ
local notation "Pages" => Bits (Nat.choose (aux k) 2) → Bits (aux k) → Bits (aux k) → ℝ

/-- x supplies the hint while y supplies the secret of the noisy equations. -/
noncomputable def panel (D : Both) (t : Rows) (x y : Ks) :=
  atCoins k y t (hint k x t) D - fair (D (hint k x t))

noncomputable def averageRank (D : Both) := 𝔼 t, (dimensionOf (panel k D t) : ℝ)

theorem column {D : Both} {P : Polynomial ℕ} {δ : ℝ}
    (hf : SmallAt k D (P.eval k)) (hc : cost ((FirstMask.budget P).eval k) δ)
    (t : Rows) (x : Ks) : (𝔼 y, |panel k D t x y|) ≤ δ := by
  simpa only [Fintype.card_unit, Nat.cast_one, one_mul,panel,atCoins] using
    HintBatches.fixed_coins k (fun _ ↦ ()) (fun _ ↦ D (hint k x t)) t
      (P := P) (fun _ ↦ hf _) hc

theorem exact_bound {D : Both} {P : Polynomial ℕ} {δ : ℝ}
    (hf : SmallAt k D (P.eval k)) (hc : cost ((FirstMask.budget P).eval k) δ) :
    trueError k D ≤ averageRank k D * δ := by
  unfold averageRank
  rw [Finset.expect_mul]
  exact Finset.expect_le_expect fun t _ ↦ diagonal (panel k D t) (column k (P := P) hf hc t)

/-- A factorization may have arbitrary real coefficients and need not be efficient. -/
def Approximates (D : Both) (r ε η : ℝ) :=
  ∃ v : Pages, (𝔼 t, (dimensionOf (v t) : ℝ)) ≤ r ∧
    (∀ t x, (𝔼 y, |panel k D t x y - v t x y|) ≤ ε) ∧
    (𝔼 t, 𝔼 y, |panel k D t y y - v t y y|) ≤ η

theorem approx_bound {D : Both} {P : Polynomial ℕ} {δ r ε η : ℝ}
    (hf : SmallAt k D (P.eval k)) (hc : cost ((FirstMask.budget P).eval k) δ)
    (ha : Approximates k D r ε η) (hδ : 0 ≤ δ+ε) :
    trueError k D ≤ η + r*(δ+ε) := by
  obtain ⟨v,hr,he,hd⟩ := ha
  refine le_trans ?_ (add_le_add hd (mul_le_mul_of_nonneg_right hr hδ))
  rw [Finset.expect_mul, ← Finset.expect_add_distrib]
  change (𝔼 t, 𝔼 y, |panel k D t y y|) ≤ _
  refine Finset.expect_le_expect ?_
  intro t _
  exact approximate (panel k D t) (v t) (column k (P := P) hf hc t) (he t) le_rfl

end

/-! ## Bounding the dimension using the acceptance functions before sampling -/

section
variable {α E G : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup G] [Module ℝ G]

theorem compose (v : α → E) (f : E →ₗ[ℝ] G) :
    dimensionOf (f ∘ v) ≤ dimensionOf v := by
  unfold dimensionOf
  rw [Set.range_comp, ← Submodule.map_span]
  exact Submodule.finrank_map_le _ _

theorem expanded {ι : Type} [Fintype ι] (v : α → E) (w : ι → E)
    (h : ∀ x, v x ∈ Submodule.span ℝ (Set.range w)) :
    dimensionOf v ≤ Fintype.card ι := by
  refine le_trans (Submodule.finrank_mono ?_) (finrank_range_le_card w)
  exact Submodule.span_le.mpr (Set.range_subset_iff.mpr h)

end

section
variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "V" => Fin (aux k) → ZMod (modulus (FreeSet.index k))
local notation "errs" => ProbComp.sampleIID (Nat.choose (aux k) 2) (narrow (FreeSet.index k))
local notation "Both" => Bits (Nat.choose (aux k) 2) → Table k → Table k → ProbComp Bool
local notation "Scores" => Table k → Table k → ℝ

noncomputable def evaluate (t : Rows) : (Scores) →ₗ[ℝ] (Ks → ℝ) where
  toFun F s :=
    (expectation errs fun f ↦ expectation errs fun g ↦ 𝔼 A, 𝔼 B,
      F (draw s (f+tag k s t) A) (draw s (g+tag k s (other k t)) B)) -
    (𝔼 X, 𝔼 Y, F X Y)
  map_add' U V' := by
    funext s
    simp only [Pi.add_apply, Finset.expect_add_distrib, expectation_add]
    abel
  map_smul' c U := by
    funext s
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
      ← Finset.mul_expect, expectation_const_mul, mul_sub]

noncomputable def response (D : Both) (t : Rows) (x : Ks) : Scores :=
  fun X Y ↦ accept (D (hint k x t) X Y)

theorem test_rank (D : Both) (t : Rows) :
    dimensionOf (panel k D t) ≤ dimensionOf (response k D t) :=
  compose (response k D t) (evaluate k t)

end

end FormalProof4FHE.LWE.GSWOneCircular.HintRank
