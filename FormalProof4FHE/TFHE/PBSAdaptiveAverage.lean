module
public import FormalProof4FHE.TFHE.PBSAdaptiveRows
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

namespace Triple
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

/-- Compare joint events by averaging over just the uniform coordinates.
The second factor can have an arbitrary discrete law. -/
theorem compare_draw {A B C : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B] [MeasurableSingletonClass C]
    [Countable C] (μ : Measure C) [IsProbabilityMeasure μ] (f : A × C → Prop) (g : B × C → Prop)
    (h : ∀ c, (𝔼 a, flag (f (a,c))) ≤ 𝔼 b, flag (g (b,c))) :
    ((uniform A).prod μ).real (Set.ofPred f) ≤ ((uniform B).prod μ).real (Set.ofPred g) := by
  rw [measureReal_def,measureReal_def,Measure.prod_apply_symm ((Set.to_countable _).measurableSet),
    Measure.prod_apply_symm ((Set.to_countable _).measurableSet)]
  apply ENNReal.toReal_mono
  · rw [← Measure.prod_apply_symm ((Set.to_countable _).measurableSet)]
    exact measure_ne_top _ _
  apply lintegral_mono
  intro c
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  exact (uniform_mean (fun a => f (a,c))).le.trans
    ((h c).trans (uniform_mean (fun b => g (b,c))).symm.le)

theorem compare_pair {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    {f : A × B → ℝ} {g : A × C → ℝ}
    (h : ∀ a, (𝔼 b, f (a,b)) ≤ 𝔼 c, g (a,c)) :
    (𝔼 w, f w) ≤ 𝔼 w, g w := by
  have eq {D : Type} [Fintype D] (u : A × D → ℝ) : (𝔼 w, u w) = 𝔼 a, 𝔼 d, u (a,d) := by
    rw [← Finset.univ_product_univ, Finset.expect_product]
  rw [eq f,eq g]
  exact Finset.expect_le_expect fun a _ => h a

variable (rows : RowLaws stock) (t : Twiddles) (reuse i j k l : Bool)

def picked (u : Sample) :=
  let f := u.1.1
  let R := u.1.2.1
  let w := u.1.2.2
  let z := withRing (setup f) R
  seen z t u.2.1 (branch f u.2 false i j) (branch f u.2 true k l) reuse w

def enabled (u : Sample) :=
  let f := u.1.1
  let z := withRing (setup f) u.1.2.1
  live z t u.2.1 (branch f u.2 false i j) (branch f u.2 true k l) reuse u.1.2.2

variable {n : ℕ} (menu : Setup stock → Vector → Fin n → Fin 2048)

def candidates (s : Setup stock) (R : RingTape) (v : Vector) (r : RowWords) :=
  ∃ a, extreme s t R v (menu s v a) r

theorem candidates_bound (s : Setup stock) (R : RingTape) (v : Vector) :
    (noises rows).real {e | candidates t menu s R v e.1} ≤ (n:ℝ)/2^52 := by
  have : IsProbabilityMeasure (pairNoise rows) := by unfold pairNoise; infer_instance
  have h : HasLaw Prod.fst (Measure.pi (rowLaw rows)) (noises rows) :=
    measurePreserving_fst.hasLaw
  rw [h.measureReal_eq (p := candidates t menu s R v) ((Set.to_countable _).measurableSet)]
  let A (a : Fin n) := Set.ofPred (extreme s t R v (menu s v a))
  refine (measureReal_mono ?_).trans ((measureReal_iUnion_fintype_le A).trans
    ((Finset.sum_le_sum (fun a _ => fixed_tail rows s t R v (menu s v a))).trans ?_))
  · intro r hr
    exact Set.mem_iUnion.mpr hr
  simp [div_eq_mul_inv]

def costly (u : Sample) :=
  enabled t reuse i j k l u ∧ candidates t menu (setup u.1.1) u.1.2.1 (picked t reuse i j k l u) u.2.1

theorem adaptive_bound :
    (law rows).real (Set.ofPred (costly t reuse i j k l menu)) ≤ (n:ℝ)/2^52 := by
  let g := fun u : (Fixed × RingTape × Vector) × Errors3 =>
    candidates t menu (setup u.1.1) u.1.2.1 u.1.2.2 u.2.1
  refine (compare_draw (noises rows) _ g ?_).trans ?_
  · intro e
    apply compare_pair
    intro f
    apply compare_pair
    intro R
    refine le_trans ?_ (uniform_mask (withRing (setup f) R) t e.1 (branch f e false i j)
      (branch f e true k l) reuse (fun v => flag (candidates t menu (setup f) R v e.1))
        (fun _ => flag_nonneg _))
    apply Finset.expect_le_expect
    intro w _
    have hand (P Q : Prop) : flag (P ∧ Q) ≤ flag P * flag Q := by
      by_cases h : P
      · rw [flag_true h,one_mul,and_iff_right h]
      · rw [flag_false h,zero_mul,flag_false (fun he => h he.1)]
    unfold costly
    exact hand _ _
  · apply Gates.average _ _ (by positivity)
    intro f
    exact candidates_bound rows t menu (setup f.1) f.2.1 f.2.2
end Triple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
