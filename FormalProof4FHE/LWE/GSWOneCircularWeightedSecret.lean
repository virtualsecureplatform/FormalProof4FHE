import FormalProof4FHE.LWE.GSWOneCircularFreeMask

/-! # A single ordinary mask matrix with a weighted monomial secret -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask
open GSWSelfKey Recycle Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {n q : ℕ} [NeZero q]
local notation "r" => n.choose 2
local notation "BMat" => Matrix (Index n) (Index n) (ZMod q)
local notation "AMat" => Table (Vec q n) r
local notation "Full" => Matrix (Fin (n+r)) (Index n) (ZMod q)

def features (a : ℕ) (s : Fin n → Bool) : Vec q (n+r) :=
  fun i ↦ Sum.elim (binaryEmbed s) (signal a s) (finSumFinEquiv.symm i)

def split : Full ≃ BMat × AMat where
  toFun X := (fun i ↦ X (finSumFinEquiv (.inr i)),
    fun j i ↦ X (finSumFinEquiv (.inl i)) j)
  invFun P i := Sum.elim (rows P.2) P.1 (finSumFinEquiv.symm i)
  left_inv X := by
    ext i j
    obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective i
    cases u <;> simp only [Equiv.symm_apply_apply] <;> rfl
  right_inv P := by
    refine Prod.ext ?_ ?_
    · ext i j; simp only [Equiv.symm_apply_apply]; rfl
    · funext i j; simp only [Equiv.symm_apply_apply]; rfl

omit [NeZero q] in
theorem linear (a : ℕ) (s : Fin n → Bool) (P : BMat × AMat) :
    features a s ᵥ* split.symm P =
      binaryEmbed s ᵥ* rows P.2 + signal a s ᵥ* P.1 := by
  funext j
  simp only [vecMul, dotProduct, Pi.add_apply]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  have hh (u : Fin n ⊕ Index n) : split.symm P (finSumFinEquiv u) =
      Sum.elim (rows P.2) P.1 u := by
    change Sum.elim (rows P.2) P.1 (finSumFinEquiv.symm (finSumFinEquiv u)) = _
    rw [Equiv.symm_apply_apply]
  simp only [features, hh, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr]
  rfl

def splitRaw : BatchTranscript (ZMod q) (n+r) r ≃ BMat × BatchTranscript (ZMod q) n r where
  toFun X := ((split X.1).1, batch (split X.1).2 X.2)
  invFun P := (split.symm (P.1, rows.symm P.2.1), P.2.2)
  left_inv X := by simp [batch]
  right_inv P := by simp [batch]

theorem separate {X Y : Type} [Fintype X] [Fintype Y] [SampleableType X] [SampleableType Y]
    (K : X × Y → ProbComp Bool) :
    evalDist (($ᵗ (X × Y)) >>= K) = evalDist (do
      let x ← $ᵗ X
      let y ← $ᵗ Y
      K (x,y)) := by
  have h := SharedRandomness.evalDist_bind_eq_of_evalDist_eq
    (FiniteProduct.evalDist_independent_uniform_product (first := X) (second := Y)) K
  simpa only [bind_assoc, pure_bind] using h.symm

variable (k : ℕ)
def problem := embeddedBatchProblem (dimension k + (dimension k).choose 2)
  ((dimension k).choose 2) ($ᵗ (Fin (dimension k) → Bool))
  (features (q := modulus k) (cutoff k)) (narrow k)

variable (O : ∀ i, ViewObserver i)
noncomputable def derived : LearningWithErrors.Adversary (problem k) :=
  fun X ↦ check k O (splitRaw X).1 (splitRaw X).2

theorem uniform_law :
    evalDist (LearningWithErrors.randomExperiment (problem k) (derived k O)) =
      evalDist (($ᵗ Coeff k) >>= ideal k O) := by
  unfold LearningWithErrors.randomExperiment problem
  rw [show LearningWithErrors.uniformDistr _ = _ from
    AffineCircular.ordinary_uniformDistr_eq_uniformSample _ _ _ _ _]
  unfold derived ideal randomTable
  rw [evalDist_bind_bijective_uniform_cross _ splitRaw.bijective
    (fun p ↦ check k O p.1 p.2), separate]

theorem real_law :
    evalDist (LearningWithErrors.realExperiment (problem k) (derived k O)) =
      evalDist (($ᵗ Coeff k) >>= play k O) := by
  simp only [LearningWithErrors.realExperiment, problem, LearningWithErrors.distr,
    embeddedBatchProblem, bind_assoc, pure_bind]
  rw [← evalDist_bind_bijective_uniform_cross split.symm split.symm.bijective, separate]
  refine evalDist_bind_congr' _ fun B ↦ ?_
  simp only [play, draw, bind_assoc, pure_bind]
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun s ↦ ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun e ↦ ?_
  refine evalDist_bind_congr' _ fun A ↦ ?_
  simp only [derived, linear, splitRaw, Equiv.coe_fn_mk, Equiv.apply_symm_apply,
    encode, add_assoc, add_comm (signal _ _ ᵥ* _) e]

theorem exact_gap :
    LearningWithErrors.realAdvantage (problem k) (derived k O) = expense k O := by
  rw [advantage_eq_boolDistAdvantage]
  unfold expense ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (real_law k O), probOutput_congr rfl (uniform_law k O)]

theorem circular_iff_weighted
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost O k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (O k))) ↔
    negligible (fun k ↦ ENNReal.ofReal
      (LearningWithErrors.realAdvantage (problem k) (derived k O))) := by
  simp only [exact_gap]
  exact circular_iff_free O hz

end FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask
