import FormalProof4FHE.LWE.GSWOneCircularMaskTransportMixSymmetric
import FormalProof4FHE.LWE.GSWOneCircularHintFamily

/-! # A Hamming-weight ticket shared across all pair calls -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.WeightTicket
open Mask.Transport.Layer (ticket supportSet)
open Product Pair Reduction GSWSampling GSWSelfKey

variable {q n r : ℕ} [NeZero q] (H : Fin (n+1) → Solver q n r) (u v : Fin n)
  (g : GSWGadget.Parameters q) (p a T : ℕ) (χ : ProbComp (ZMod q))

theorem invariant (σ : Equiv.Perm (Fin n)) (s : Fin n → Bool) :
    ticket (s ∘ σ) = ticket s := by
  apply Fin.ext
  change (supportSet (s ∘ σ)).card = (supportSet s).card
  have he : (supportSet (s ∘ σ)).map σ.toEmbedding = supportSet s := by
    ext i
    obtain ⟨j,rfl⟩ := σ.surjective i
    simp [supportSet]
  rw [← he, Finset.card_map]

def fail (x : (Fin n → Bool) × BatchTranscript (ZMod q) n r) :=
  fails u v (H (ticket x.1)) a T x

theorem all_miss (hu : u ≠ v) :
    Pr[fun t ↦ ∀ b, miss g p a (expand u v (H b)) T t |
      tapes χ n r (errorCount g n p)] ≤
    ((n^2:ℕ):ℝ≥0∞) * Pr[fail H u v a T | instanceDraw n r χ] := by
  let F := fun (ij : Fin n × Fin n) t ↦
    fail H u v a T (project (m := errorCount g n p) (move u v ij.1 ij.2) t)
  refine le_trans ?_ ((probEvent_exists_finset_le_sum Finset.univ
    (tapes χ n r (errorCount g n p)) F).trans ?_)
  · apply probEvent_mono''
    intro t h
    obtain ⟨i,j,hij,hij'⟩ := h (ticket t.1)
    refine ⟨(i,j), Finset.mem_univ _, ?_⟩
    obtain ⟨hi,hj⟩ := move_apply u v i j hu hij
    simp only [F, fail, project, invariant, fails, expand, pull_value,
      binaryEmbed, Function.comp_apply, hi, hj] at hij' ⊢
    exact hij'
  · refine le_trans (b := ∑ _ : Fin n × Fin n,
        Pr[fail H u v a T | instanceDraw n r χ]) (Finset.sum_le_sum fun ij _ ↦ ?_)
        (by simp [sq, nsmul_eq_mul])
    have he := probEvent_congr' (p := fail H u v a T) (q := fail H u v a T)
      (fun _ _ ↦ Iff.rfl) (project_law (move u v ij.1 ij.2) χ r (errorCount g n p))
    rw [probEvent_map] at he
    exact he.le

end FormalProof4FHE.LWE.GSWOneCircular.WeightTicket

namespace FormalProof4FHE.LWE.GSWOneCircular.WeightTicket
open IntervalCover GSWSampling Prediction Reduction WeakCompiler Security Product
  RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Mask.Transport.Layer (dimPoly dim_eval)
open Hint (mass)

abbrev Index (k : ℕ) := Fin (dimension k + 1)

variable {r : ℕ → ℕ} (H : ∀ k, Index k → Algorithm k (r k))

def plans (k : ℕ) (b : Index k) : Plan k (r k) :=
  Product.compiler (native k) (publicSamples k) (levelAt k)
    (Pair.expand (first k) (second k) (H k b))

noncomputable def failure (k : ℕ) :=
  Pr[fail (H k) (first k) (second k) (levelAt k) (precision k) |
    Pair.instanceDraw (dimension k) (r k) (narrow k)].toReal

theorem joint_mass (k : ℕ) (hk : Ready k) :
    1 ≤ mass (r := r) (I := Index) (plans H) k + (dimension k:ℝ)^2 * failure H k := by
  let F := fun b : Index k ↦ Pair.expand (first k) (second k) (H k b)
  let B := fun b ↦ miss (native k) (publicSamples k) (levelAt k) (F b) (precision k)
  let S := tapes (narrow k) (dimension k) (r k) (count k)
  have hu : Pr[fun t ↦ ∃ b, ¬ B b t | S].toReal ≤ mass (r := r) (I := Index) (plans H) k := by
    refine (Hint.union S B).trans (Finset.sum_le_sum fun b _ ↦ ?_)
    exact sub_le_sub_left (ENNReal.toReal_mono probEvent_ne_top
      (failure_le (native k) (publicSamples k) (levelAt k) (F b) (precision k)
        (narrowPrecision k) rfl (stretch hk) (narrow k) (narrow_support_bound k))) _
  have hf : Pr[fun t ↦ ∀ b, B b t | S].toReal ≤ (dimension k:ℝ)^2 * failure H k := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) probEvent_ne_top)
      (all_miss (H k) (first k) (second k) (native k)
        (publicSamples k) (levelAt k) (precision k) (narrow k) (distinct k))
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_pow] at h
    exact h
  have ht := congrArg ENNReal.toReal (probEvent_compl S (fun t ↦ ∀ b, B b t))
  rw [ENNReal.toReal_add probEvent_ne_top probEvent_ne_top] at ht
  simp only [not_forall, probFailure_eq_zero, tsub_zero, ENNReal.toReal_one] at ht
  linarith only [ht,hu,hf]

theorem circular (D : ∀ k, ViewObserver k)
    (hp : ∀ᶠ k in Filter.atTop, (dimension k:ℝ)^2 * failure H k ≤ 1/2)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal
      (Hint.gap (r := r) (I := Index) (plans H) (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) := by
  refine Hint.circular (r := r) (I := Index) (plans H) (2*(dimPoly+1)) D ?_ hz hc
  filter_upwards [hp, eventually_ready] with k hh hk
  have h : 1/2 ≤ mass (r := r) (I := Index) (plans H) k := by
    linarith only [joint_mass H k hk, hh]
  have he : (2*(dimPoly+1)).eval k = 2 * Fintype.card (Index k) := by
    simp [Index, dim_eval]
  rw [he, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (Fintype.card (Index k)))]

end FormalProof4FHE.LWE.GSWOneCircular.WeightTicket
