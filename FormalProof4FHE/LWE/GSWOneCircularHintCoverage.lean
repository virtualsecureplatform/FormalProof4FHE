import FormalProof4FHE.LWE.GSWOneCircularHintTrial

/-! # Amplification on a common set of favorable first columns -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Blocks
open Pair

variable {q n r : ℕ} [NeZero q] (χ : ProbComp (ZMod q))
  (F : Draw q n (r+1) → Prop) (u v : Fin n)

def rotated (i j : Fin n) (x : Draw q n (r+1)) :=
  let σ := move u v i j
  F (x.1 ∘ σ, act σ x.2)

def rich (p : ℕ) (x : Seed q n) :=
  ∀ i j, i ≠ j → ¬ poor χ (rotated F u v i j) p x

def covered (m : ℕ) (t : Draw q n (m*r+1)) :=
  ∀ i j, i ≠ j → ¬ nonePass (rotated F u v i j) m t

theorem conditional (p : ℕ) (hn : 0 < n) (x : Seed q n) (h : rich χ F u v p x) :
    1/2 ≤ Pr[covered F u v ((2*n)^2*p) |
      (joined x) <$> ProbComp.sampleIID ((2*n)^2*p) (ProbComp.sampleIID r (column n χ))].toReal := by
  classical
  let m := (2*n)^2*p
  let S := (joined x) <$> ProbComp.sampleIID m (ProbComp.sampleIID r (column n χ))
  let B := fun ij : Fin n × Fin n ↦ fun t : Draw q n (m*r+1) ↦
    ij.1 ≠ ij.2 ∧ nonePass (rotated F u v ij.1 ij.2) m t
  have hb (ij : Fin n × Fin n) : ((2*n:ℕ):ℝ)^2 * Pr[B ij | S].toReal ≤ 1 := by
    by_cases hij : ij.1 = ij.2
    · simp [B,hij]
    simp only [B,hij, ne_eq, not_false_eq_true, true_and, S, probEvent_map, nonePass,
      slice_joined]
    exact retry (d := 2*n) (ProbComp.sampleIID r (column n χ))
      (fun A ↦ rotated F u v ij.1 ij.2 (x.1,small x A)) (not_lt.mp (h _ _ hij))
  have hu : Pr[fun t ↦ ¬ covered F u v m t | S] ≤ ∑ ij, Pr[B ij | S] := by
    refine le_trans ?_ (probEvent_exists_finset_le_sum Finset.univ S B)
    apply probEvent_mono''
    intro t ht
    unfold covered at ht
    push Not at ht
    obtain ⟨i,j,hij,hf⟩ := ht
    exact ⟨(i,j),Finset.mem_univ _,hij,hf⟩
  have ha := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ probEvent_ne_top) hu
  rw [ENNReal.toReal_sum (fun _ _ ↦ probEvent_ne_top)] at ha
  have he := mul_le_mul_of_nonneg_left ha (sq_nonneg ((2*n:ℕ):ℝ))
  rw [Finset.mul_sum] at he
  have hd := he.trans (Finset.sum_le_sum fun ij _ ↦ hb ij)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, mul_one] at hd
  have ht := congrArg ENNReal.toReal (probEvent_compl S (covered F u v m))
  rw [ENNReal.toReal_add probEvent_ne_top probEvent_ne_top] at ht
  simp only [probFailure_eq_zero, tsub_zero, ENNReal.toReal_one] at ht
  change 1/2 ≤ Pr[covered F u v m | S].toReal
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^2 by positivity)
  nlinarith only [hd, congrArg (fun x : ℝ ↦ (n:ℝ)^2 * x) ht, sq_nonneg (n:ℝ)]

theorem coverage (p : ℕ) (hn : 0 < n) :
    Pr[rich χ F u v p | seed n χ].toReal ≤
      2 * Pr[covered F u v ((2*n)^2*p) | Pair.instanceDraw n ((2*n)^2*p*r+1) χ].toReal := by
  classical
  let m := (2*n)^2*p
  have hh := probEvent_congr' (p := covered F u v m) (q := covered F u v m)
    (fun _ _ ↦ Iff.rfl) (grouped_law (n := n) (r := r) (m := m) χ)
  rw [hh, grouped, probEvent_bind_eq_tsum, tsum_fintype, probEvent_eq_sum_fintype_ite,
    ENNReal.toReal_sum, ENNReal.toReal_sum, Finset.mul_sum]
  · apply Finset.sum_le_sum
    intro x _
    rw [ENNReal.toReal_mul]
    split
    next hx =>
      have h := conditional χ F u v p hn x hx
      simp only [map_eq_bind_pure_comp, Function.comp_def] at h
      nlinarith only [mul_le_mul_of_nonneg_left h
        (show 0 ≤ Pr[= x | seed n χ].toReal from ENNReal.toReal_nonneg)]
    next => rw [ENNReal.toReal_zero]; positivity
  · exact fun _ _ ↦ ENNReal.mul_ne_top probOutput_ne_top probEvent_ne_top
  · intro x _
    split
    · exact probOutput_ne_top
    · simp

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Blocks
