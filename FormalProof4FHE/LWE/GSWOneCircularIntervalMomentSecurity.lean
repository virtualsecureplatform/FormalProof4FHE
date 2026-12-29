import FormalProof4FHE.LWE.GSWOneCircularIntervalMomentStored

/-! # Equivalence of the independent-set comparison and the full game -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalMoment
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding mass
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ActiveSet (Full)
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux index)


open TableMoment (gateBound)
open TableParity (Near)
open PositiveSet (Stable)

section
local notation "regular" => OuterLWE.Secure index aux
open Tangent.Clique.Direct.Flip.Original (size size_eq)

noncomputable def costPoly (P : Polynomial ℕ) :=
  let x := (Polynomial.X + 1)^2
  let a := x * (4*x + 2)
  let z := (size+1)*rowPolynomial*x*(x*(2*a)+a)
  2*(z+(z+P)+1)+3

theorem eval_cost (P : Polynomial ℕ) (i : ℕ) :
    (costPoly P).eval i = FirstMask.gates (dimension i) (count i) (width i) (P.eval i) := by
  simp only [costPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,size_eq,rowPolynomial_eval]
  rfl

theorem budget (hl : regular) (h : Full) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i, 0 ≤ ε i ∧ Near (noise i) (StoredParity.signal (native i) (n := dimension i)
        (publicSamples i)) (gateBound (dimension i) (count i) (width i) (P.eval i)) (ε i) := by
  obtain ⟨ε,he,hu⟩ := SecretFilter.uniform_real hl h (costPoly (costPoly P+costPoly P+1))
  refine ⟨ε,he,fun i ↦ ⟨(hu i).1,?_⟩⟩
  have hi := near i (hu i).2
  simp only [eval_cost,Polynomial.eval_add,Polynomial.eval_one] at hi
  exact hi

theorem decay : negligible (fun i ↦ ENNReal.ofReal ((1/2:ℝ)^dimension i)) := by
  refine negligible_of_eventuallyLE (Eventually.of_forall fun i ↦ ?_) TableParity.decay
  exact ENNReal.ofReal_le_ofReal
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (IntervalTriangle.room i))

def SmallMoment := ∀ (P : Polynomial ℕ) (D : Observers), Small D P →
  negligible (fun i ↦ ENNReal.ofReal (average i (D i)))

theorem necessary (hl : regular) (h : Full) : SmallMoment := by
  intro P D hd
  obtain ⟨ε,he,hn⟩ := budget hl h P
  refine negligible_of_eventuallyLE ?_ (TableMoment.tiny (J := id)
    (fun _ ↦ le_rfl) decay he (fun i ↦ (hn i).1))
  filter_upwards [FreeSet.ready] with i hi
  exact ENNReal.ofReal_le_ofReal (Finset.expect_le (inhabited i hi) fun A _ ↦
    estimate i (hd i) (hn i).2 A)

theorem stable (D : Observers) (h : negligible (fun i ↦ ENNReal.ofReal (average i (D i)))) :
    negligible (fun i ↦ ENNReal.ofReal (PositiveSet.mean i (D i))) := by
  refine TableMoment.root (fun _ ↦ Finset.expect_nonneg fun _ _ ↦
    Finset.expect_nonneg fun _ _ ↦ abs_nonneg _) ?_
    (TableMoment.scale (J := id) (fun _ ↦ le_rfl) (fun i ↦ positive i (D i)) h)
  exact FreeSet.ready.mono fun i hi ↦ combined i hi (D i)

theorem sufficient (h : SmallMoment) : Stable := fun P D hd ↦ stable D (h P D hd)

theorem full_iff (hl : regular) : Full ↔ SmallMoment :=
  ⟨necessary hl,fun h ↦ PositiveSet.sufficient hl (sufficient h)⟩

theorem independent_iff (hl : regular) : Full ↔ Stable :=
  ⟨fun h ↦ sufficient (necessary hl h),PositiveSet.sufficient hl⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.IntervalMoment
