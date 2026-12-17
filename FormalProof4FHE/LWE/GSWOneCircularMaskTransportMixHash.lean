import FormalProof4FHE.LWE.GSWOneCircularMaskTransportMix

/-! # Fixed targets in a random public subset-sum table -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Mix
open LeftoverHash

variable {G : Type} [AddCommGroup G] {r : ℕ} (t : G)

def pack : ((Fin r → G) × (Fin 1 → G)) ≃ (Fin (r+1) → G) where
  toFun x := Fin.cons (t - x.2 0) x.1
  invFun A := (fun i ↦ A i.succ, fun _ ↦ t - A 0)
  left_inv x := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · simp
    · fin_cases j; simp
  right_inv A := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

theorem hit (A : Fin r → G) (c : Fin r → Bool) :
    binarySubsetSum (pack t (A,fun _ ↦ binarySubsetSum A c)) (Fin.cons true c) = t := by
  simp [pack, binarySubsetSum, Fin.sum_univ_succ]

def missing (A : Fin r → G) := ¬∃ c, binarySubsetSum A c = t

variable [Fintype G] [DecidableEq G] [SampleableType G]

theorem fixed_bound (r : ℕ) :
    Pr[missing t | ($ᵗ (Fin (r+1) → G))].toReal ≤ Recycle.cost r 1 (Fintype.card G) := by
  classical
  let K := fun (A : Fin r → G) (U : Fin 1 → G) ↦ (pure (pack t (A,U)) : ProbComp _)
  let S := do
    let A ← $ᵗ (Fin r → G)
    let c ← $ᵗ Recycle.Coins r 1
    K A (Recycle.mix A c)
  have he : evalDist (do
      let A ← $ᵗ (Fin r → G)
      let U ← $ᵗ (Fin 1 → G)
      K A U) = evalDist ($ᵗ (Fin (r+1) → G)) := by
    have h := evalDist_map_bijective_uniform_cross (α := (Fin r → G) × (Fin 1 → G))
      (pack (r := r) t) (pack t).bijective
    rw [map_eq_bind_pure_comp, evalDist_bind, ← FiniteProduct.evalDist_independent_uniform_product,
      ← evalDist_bind] at h
    simpa only [K, Function.comp_def, bind_assoc, pure_bind] using h
  have hd : tvDist S ($ᵗ (Fin (r+1) → G)) ≤ Recycle.cost r 1 (Fintype.card G) := by
    have h := Recycle.hash K
    unfold tvDist at h
    rw [he] at h
    exact h
  have hz : Pr[missing t | S] = 0 := by
    apply probEvent_eq_zero_iff.mpr
    intro X hx hn
    simp only [S,K,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hx
    obtain ⟨A,_,c,_,rfl⟩ := hx
    apply hn
    refine ⟨Fin.cons true (c 0), ?_⟩
    have hc : Recycle.mix A c = fun _ ↦ binarySubsetSum A (c 0) := by
      funext i; fin_cases i; rfl
    rw [hc]
    exact hit t A _
  let test := fun A : Fin (r+1) → G ↦ decide (missing t A)
  have h := (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    ((tvDist_map_le test _ _).trans hd)
  simpa only [probOutput_map, test, decide_eq_true_eq, hz, ENNReal.toReal_zero, zero_sub,
    abs_neg, abs_of_nonneg ENNReal.toReal_nonneg] using h

theorem all_bound {ι : Type} [Fintype ι] (T : ι → G) (r : ℕ) :
    Pr[fun A ↦ ¬∀ i, ∃ c, binarySubsetSum A c = T i | ($ᵗ (Fin (r+1) → G))].toReal ≤
      Recycle.cost r (Fintype.card ι) (Fintype.card G) := by
  let S := ($ᵗ (Fin (r+1) → G))
  let B := fun i ↦ (missing (r := r+1) (T i))
  have hu : Pr[fun A ↦ ¬∀ i, ∃ c, binarySubsetSum A c = T i | S] ≤ ∑ i, Pr[B i | S] := by
    refine le_trans ?_ (probEvent_exists_finset_le_sum Finset.univ S B)
    apply probEvent_mono''
    intro A h
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact ⟨i, Finset.mem_univ _, hi⟩
  have ha := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ probEvent_ne_top) hu
  rw [ENNReal.toReal_sum (fun _ _ ↦ probEvent_ne_top)] at ha
  refine ha.trans ((Finset.sum_le_sum fun i _ ↦ fixed_bound (T i) r).trans ?_)
  simp [Recycle.cost]

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Mix
