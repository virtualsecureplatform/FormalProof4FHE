import FormalProof4FHE.LWE.GSWOneCircularFiberPad

/-! # One binary LWE test for a full fiber of Walsh coefficients -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Parity
open Prediction Restriction GSWSampling GSWStoredSecurityView

variable {q n r d l : ℕ} [NeZero q] (E : Fin d ⊕ Fin l ≃ Fin n)
  (e : Fin r ⊕ Fin r ≃ Fin d) (χ : ProbComp (ZMod q))
  (g : GSWGadget.Parameters q) (p : ℕ) (D : Observer g n p) (a : Bits d)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)

def fiberShift (t : ℤ) (z : Bits r) (b : Bits l) (y : Bits d) :=
  if score e a z y = t then stamp g p (join E Bool (y,b)) else 0

def fiberView (t : ℤ) (z : Bits r) (b : Bits l) (X : Raw) : ProbComp Bool := do
  let y ← $ᵗ Bits d
  D (storeTranscript g (X + fiberShift E e g p a t z b y))

def fiberSide (t : ℤ) := twoStage E e (first e a) (second e a) (fiberView E e g p D a t)

theorem fiber_uniform (t : ℤ) :
    evalDist (LearningWithErrors.randomExperiment (binary r M χ) (fiberSide E e g p D a t)) =
      evalDist (do
        let _ ← $ᵗ Bits r
        let _ ← $ᵗ Bits l
        let X ← $ᵗ Raw
        liftObserver g n p D X) := by
  unfold fiberSide
  rw [uniform_twoStage]
  refine evalDist_bind_congr' _ fun c ↦ ?_
  refine evalDist_bind_congr' _ fun b ↦ ?_
  unfold fiberView
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Bits d) (by simp)]
  refine evalDist_bind_congr' _ fun y ↦ ?_
  let P := Equiv.addRight (fiberShift E e g p a t (publicBits (first e a) (second e a) c) b y)
  exact evalDist_bind_bijective_uniform_cross P P.bijective (liftObserver g n p D)

theorem join_mask (s : Bits n) (w : Bits d) :
    join E Bool (combine ((join E Bool).symm s).1 w, ((join E Bool).symm s).2) =
      combine s (extendMask E w) := by
  funext i
  obtain ⟨j, rfl⟩ := E.surjective i
  cases j <;> simp [join, extendMask, combine, emptyBits]

def fiberBranch (t : ℤ) (w : Bits d) :=
  if walsh a w = t then masked χ g p D (extendMask E w) else base χ g p D

def fiberGame (t : ℤ) := ($ᵗ Bits d) >>= fiberBranch E χ g p D a t

theorem fiber_real (t : ℤ) :
    evalDist (LearningWithErrors.realExperiment (binary r M χ) (fiberSide E e g p D a t)) =
      evalDist (fiberGame E χ g p D a t) := by
  unfold fiberSide fiberGame
  rw [real_twoStage]
  let K := fun (x : Bits n × Raw) (y : Bits d) ↦
    D (storeTranscript g (x.2 + fiberShift E e g p a t
      (sketch e (first e a) (second e a) ((join E Bool).symm x.1).1)
      ((join E Bool).symm x.1).2 y))
  trans evalDist (Pair.instanceDraw n M χ >>= fun x ↦ ($ᵗ Bits d) >>= fun w ↦
    K x (combine ((join E Bool).symm x.1).1 w))
  · refine evalDist_bind_congr' _ fun x ↦ ?_
    let P := flipBy ((join E Bool).symm x.1).1
    exact (evalDist_bind_bijective_uniform_cross P P.bijective (K x)).symm
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun w ↦ ?_
  by_cases h : walsh a w = t <;>
    simp [K, fiberShift, score_eq, join_mask, fiberBranch, h, masked, view, base]

theorem fiber_signed :
    (Pr[= true | fiberGame E χ g p D a 1]).toReal -
      (Pr[= true | fiberGame E χ g p D a (-1)]).toReal = fiber E χ g p D a := by
  unfold fiberGame
  rw [BlockBinary.probOutput_bind_uniform_fintype_toReal,
    BlockBinary.probOutput_bind_uniform_fintype_toReal, ← sub_div, ← Finset.sum_sub_distrib,
    fiber_eq]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rcases unit a w with h|h <;> simp [fiberBranch, h, gap]

def fiberTest := Prefix.contrast (fiberSide E e g p D a 1) (fiberSide E e g p D a (-1))

theorem fiber_cost : |fiber E χ g p D a| =
    2 * LearningWithErrors.realAdvantage (binary r M χ) (fiberTest E e g p D a) := by
  rw [← fiber_signed E χ g p D a]
  exact Prefix.contrast_eq χ _ _ _ _ (fiber_real E e χ g p D a 1)
    (fiber_real E e χ g p D a (-1))
    ((fiber_uniform E e χ g p D a 1).trans (fiber_uniform E e χ g p D a (-1)).symm)

end FormalProof4FHE.LWE.GSWOneCircular.Parity
