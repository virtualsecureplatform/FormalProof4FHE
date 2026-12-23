import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedOrientationSwap
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedOrientationProbability
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedOrientationDecision

/-! # Full-view decision security after independently orienting the chosen unequal pairs -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine (Secret)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "d" => depth k
local notation "w" => scale k ^ 3
local notation "H" => depth k * scale k ^ 3
local notation "Z" => Bits (H)
local notation "A" => Bits (depth k)
local notation "B" => Bits (H - depth k)

open Tangent.Clique.Direct.Complement (zero_score)
variable (D : ViewObserver k)

local notation "g" => native k
local notation "p" => publicSamples k

noncomputable def diagonal (z : Z) (b : B) := 𝔼 a, tableAt k D z b a a

noncomputable def baseline (z : Z) (b : B) :=
  𝔼 a, observe k D (key k z b a) (blank k)

/-- A fixed choice of the orientation string may use the entire exterior
and all parities. If a group is missing, leave the message untouched. -/
noncomputable def endpoint (z : Z) (b : B) (c : A) :=
  if ready k z then (𝔼 a, tableAt k D z b a c) else diagonal k D z b

noncomputable def redraw (z : Z) (b : B) := 𝔼 c, endpoint k D z b c

noncomputable def redrawError :=
  |(𝔼 z, 𝔼 b, redraw k D z b) - Extrapolate.score (zero g N p (fresh k)) D|

theorem diagonal_eq : accepted k D id = 𝔼 z, 𝔼 b, diagonal k D z b := by
  rw [accepted,average]
  simp only [diagonal,tableAt,observe_mark,id_eq]

theorem baseline_eq :
    Extrapolate.score (zero g N p (fresh k)) D = 𝔼 z, 𝔼 b, baseline k D z b := by
  rw [zero_score,average]
  simp only [baseline,observe_blank]

theorem unit_range (s t : Secret k) : 0 ≤ observe k D s t ∧ observe k D s t ≤ 1 := by
  unfold observe Extrapolate.score
  refine ⟨ENNReal.toReal_nonneg,?_⟩
  rw [← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one

def Bound (δ : ℝ) := ∀ z b t,
  (𝔼 a, difference k D (key k z b a) t) ≤ δ

theorem endpoint_bound {δ : ℝ} (h : Bound k D δ) (z : Z) (b : B) (c : A) :
    |endpoint k D z b c - baseline k D z b| ≤ δ + if ¬ready k z then (1:ℝ) else 0 := by
  by_cases hz : ready k z
  · rw [endpoint,ite_eq_left hz,ite_eq_right (not_not.mpr hz),add_zero,
      baseline,← Finset.expect_sub_distrib]
    exact (Finset.abs_expect_le _ _).trans (h z b (key k z b c))
  have hn : 0 ≤ δ := le_trans (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _)
    (h z b (key k z b c))
  rw [endpoint,ite_eq_right hz,ite_eq_left hz,diagonal,baseline,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (le_trans (b := (1:ℝ))
    (Finset.expect_le Finset.univ_nonempty ?_) (le_add_of_nonneg_left hn))
  intro a _
  unfold tableAt
  have hv := unit_range k D (key k z b a) (key k z b a)
  have hw := unit_range k D (key k z b a) (blank k)
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

theorem redraw_bound {δ : ℝ} (h : Bound k D δ) : redrawError k D ≤ δ + failure k := by
  rw [redrawError,baseline_eq,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  unfold failure
  conv_rhs => lhs; rw [← Finset.expect_const (Finset.univ_nonempty (α := Z)) δ]
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro z _
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty ?_)
  intro b _
  rw [redraw,← Finset.expect_const (Finset.univ_nonempty (α := A)) (baseline k D z b),
    ← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty
    fun c _ ↦ endpoint_bound k D h z b c)

theorem secure (hl : Hard depth) (P : Polynomial ℕ) (O : ∀ j, ViewObserver j)
    (ho : Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Small O P) :
    negligible (fun j ↦ ENNReal.ofReal (redrawError j (O j))) := by
  obtain ⟨δ,hd,hu⟩ := decision hl P
  refine negligible_of_le ?_ (negligible_ofReal_add hd failure_small)
  intro j
  exact ENNReal.ofReal_le_ofReal (redraw_bound j _ (hu j _ (ho j)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
