import FormalProof4FHE.LWE.GSWOneCircularVote

/-! # A simultaneous bound for all decoded coordinates -/

open OracleComp
open scoped FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.Span
open BoundedMoment Prediction

theorem bind_E {A B : Type} [Fintype A] [Fintype B] (P : ProbComp A) (K : A → ProbComp B)
    (f : B → ℝ) :
    expectation (P >>= K) f = expectation P (fun x ↦ expectation (K x) f) :=
  expectation_bind P K f

def miss {A : Type} [DecidableEq A] (s x : A) : ℝ := if x = s then 0 else 1

variable {G : Type} [AddCommGroup G] [Fintype G] [SampleableType G]
  (m : ℕ) (F : G → ProbComp Bool) (L : G →+ F₂)

noncomputable def bias := meanVote (($ᵗ G) >>= agreement F L)

theorem bit_bound (x : G) (b o : Bool) (hb : L x = code b) (ho : o = decide (0 ≤ bias F L)) :
    (bias F L)^2 * expectation
      (($ᵗ Seed G m) >>= fun R ↦ output m F R (guess m L R) o x) (miss b) ≤ 1 / 2^m := by
  let P := ($ᵗ Seed G m) >>= fun R ↦ raw m F x R >>= fun v ↦ pure (labelled m (guess m L R) v)
  have hp : evalDist (corrected m b <$> P) = evalDist (answers m (agreement F L)) := by
    simpa only [P, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] using
      labelled_law m F L x b hb
  have hm := moment m (agreement F L)
  change expectation (answers m (agreement F L))
    (fun v ↦ (total m v - 2^m * bias F L)^2) ≤ (2:ℝ)^m at hm
  rw [← expectation_congr_evalDist hp, expectation_map] at hm
  have he : (($ᵗ Seed G m) >>= fun R ↦ output m F R (guess m L R) o x) =
      majority m o <$> P := by
    simp only [P, output, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  rw [he, expectation_map]
  have h : (2^m * bias F L)^2 * expectation P (fun v ↦ miss b (majority m o v)) ≤ (2:ℝ)^m := by
    rw [← expectation_const_mul]
    refine le_trans (mono_E P ?_) hm
    intro v
    unfold miss
    split
    · rw [mul_zero]; exact sq_nonneg _
    next hv =>
      have hs := mul_nonpos_of_nonneg_of_nonpos
        (show (0:ℝ) ≤ 2^m by positivity) (miss_sign m _ o ho b v hv)
      rw [mul_one]
      nlinarith only [hs, sq_nonneg (total m (corrected m b v))]
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^m by positivity)
  rw [mul_one]
  convert h using 1
  ring

variable {d : ℕ} (basis : Fin d → G) (s : Bits d)

def decode (R : Seed G m) (g : Seed F₂ m) (o : Bool) :=
  Fin.mOfFn d fun i ↦ output m F R g o (basis i)

def idealDecode (o : Bool) : ProbComp (Bits d) := do
  let R ← $ᵗ Seed G m
  decode m F basis R (guess m L R) o

theorem simultaneous (o : Bool) (hs : ∀ i, L (basis i) = code (s i))
    (ho : o = decide (0 ≤ bias F L)) :
    (bias F L)^2 * expectation (idealDecode m F L basis o) (miss s) ≤ d / (2:ℝ)^m := by
  have hu (v : Bits d) : miss s v ≤ ∑ i, miss (s i) (v i) := by
    have nn (i : Fin d) (_ : i ∈ Finset.univ) : 0 ≤ miss (s i) (v i) := by
      unfold miss; split <;> norm_num
    by_cases hv : v = s
    · simpa only [miss, hv, ite_true] using Finset.sum_nonneg nn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    exact le_trans (by simp [miss, hi, hv] : miss s v ≤ miss (s i) (v i))
      (Finset.single_le_sum nn (Finset.mem_univ i))
  refine (mul_le_mul_of_nonneg_left (mono_E _ hu) (sq_nonneg _)).trans ?_
  rw [sum_E, Finset.mul_sum]
  refine le_trans (b := ∑ _ : Fin d, 1 / (2:ℝ)^m) (Finset.sum_le_sum ?_) (by simp [div_eq_mul_inv])
  intro i _
  have h := bit_bound m F L (basis i) (s i) o (hs i) ho
  have hp : evalDist ((fun v ↦ v i) <$> idealDecode m F L basis o) =
      evalDist (($ᵗ Seed G m) >>= fun R ↦ output m F R (guess m L R) o (basis i)) := by
    unfold idealDecode decode
    rw [map_bind]
    refine evalDist_bind_congr' _ fun R ↦ ?_
    simpa using FiniteProduct.evalDist_map_fin_mOfFn_apply d
      (fun j ↦ output m F R (guess m L R) o (basis j)) i id
  rw [← expectation_congr_evalDist hp, expectation_map] at h
  exact h

end FormalProof4FHE.LWE.GSWOneCircular.Span
