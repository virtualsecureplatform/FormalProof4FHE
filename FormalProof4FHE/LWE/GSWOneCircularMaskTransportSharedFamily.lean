import FormalProof4FHE.LWE.GSWOneCircularMaskTransportSharedEliminate

/-! # The reduced public search problem for one pair at one gadget weight -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.WeightTicket
open IntervalCover Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open WeakCompiler (candidate)
open Mask.Transport.Layer (dimPoly dim_eval)

structure Choice (n r : ℕ) where
  data : Mixed.Normal.Data n r
  pivot : Fin n
  scalar : ℤ

abbrev Choose (k m : ℕ) := Fraction.Masks k m → Choice (dimension k) m

variable {r : ℕ → ℕ} (d : ℕ) (H : ∀ k, Choose k (r k))

def complete (k : ℕ) : Search k (r k) := fun A ↦
  let c := H k A
  eliminate (A,0) c.data (first k) (second k) (2^levelAt k) c.pivot c.scalar

def cost (k : ℕ) (A : Fraction.Masks k (r k)) :=
  let c := H k A
  let R := upper (A,0) c.data (first k) (second k) (2^levelAt k) c.pivot c.scalar
  4 * (modulus k * ((∑ a, Fraction.charge (dimension k) (narrowPrecision k) (c.data.digits a)) +
    ∑ i, ∑ a, (c.data.B i a).natAbs * narrowPrecision k)) +
    Hint.Gram.bound d R + 4 * (modulus k + dimension k * modulus k)

theorem passes_iff (k : ℕ) (A : Fraction.Masks k (r k)) :
    passes d (complete H) k A ↔ cost d H k A ≤ 4 * modulus k * precision k :=
  cost_iff _ _ _ _ _ _ _ _ _ _

noncomputable def rate (k : ℕ) :=
  Pr[fun A ↦ cost d H k A ≤ 4 * modulus k * precision k |
    $ᵗ Fraction.Masks k (r k)].toReal

noncomputable def rowPoly (P R : Polynomial ℕ) := (2 * dimPoly)^2 * P * R

theorem polynomial_rows (P R : Polynomial ℕ) (k : ℕ) (hr : r k ≤ R.eval k) :
    rows r P k ≤ (rowPoly P R).eval k := by
  simp only [rowPoly, rows, copies, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_ofNat, dim_eval]
  exact Nat.mul_le_mul_left _ hr

def compilation (P : Polynomial ℕ) :=
  plans (r := rows r P) (select (passes d (complete H)) (attempt (complete H)) P)

theorem circular_of_choice (P : Polynomial ℕ) (D : ∀ k, ViewObserver k)
    (hp : ∀ᶠ k in Filter.atTop, 1 ≤ ((P.eval k : ℕ) : ℝ) * rate d H k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal (Hint.gap (r := rows r P) (I := Index)
      (compilation d H P) (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) := by
  refine circular_of_certificates d (complete H) P D ?_ hz hc
  filter_upwards [hp] with k hk
  have he : passes d (complete H) k = fun A ↦ cost d H k A ≤ 4 * modulus k * precision k :=
    funext fun A ↦ propext (passes_iff d H k A)
  rw [he]
  exact hk

end FormalProof4FHE.LWE.GSWOneCircular.WeightTicket
