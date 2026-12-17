import FormalProof4FHE.LWE.GSWOneCircularReorderFamily

/-! # A path from a random control order to the original order -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Swap
open GSWSampling Prediction Interaction Extrapolate GSWStoredSecurityView

variable {n : ℕ}

def path (π : Equiv.Perm (Fin n)) : ℕ → Equiv.Perm (Fin n)
  | 0 => π
  | t+1 =>
    let σ := path π t
    if h : t < n then Equiv.swap ⟨t,h⟩ (σ ⟨t,h⟩) * σ else σ

theorem step (π : Equiv.Perm (Fin n)) (i : Fin n) :
    path π (i.val+1) = Equiv.swap i (path π i.val i) * path π i.val := by
  rw [path, dite_eq_left i.isLt]

theorem fixed (π : Equiv.Perm (Fin n)) (t : ℕ) (ht : t ≤ n)
    (i : Fin n) (hi : i.val < t) : path π t i = i := by
  induction t with
  | zero => omega
  | succ t ih =>
    let j : Fin n := ⟨t,ht⟩
    rw [show t+1 = j.val+1 from rfl,step,Equiv.Perm.mul_apply]
    by_cases hij : i = j
    · rw [hij,Equiv.swap_apply_right]
    have he := ih (by omega) (by
      have : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      change i.val ≠ t at this
      omega)
    have hn : i ≠ path π t j := fun h ↦ hij ((path π t).injective (he.trans h))
    change Equiv.swap j (path π t j) (path π t i) = i
    rw [he]
    exact Equiv.swap_apply_of_ne_of_ne hij hn

theorem finish (π : Equiv.Perm (Fin n)) : path π n = 1 :=
  Equiv.ext fun i ↦ fixed π n le_rfl i i.isLt

variable {q : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)

omit [NeZero q] in
theorem compose (π σ : Equiv.Perm (Fin n)) (X : StoredView g n p) :
    permute g p σ (permute g p π X) = permute g p (π*σ) X := by
  refine Prod.ext rfl ?_
  apply Vector.ext
  intro i hi
  simp [permute,Vector.get]
  rfl

omit [NeZero q] in
theorem one (X : StoredView g n p) : permute g p 1 X = X := by
  refine Prod.ext rfl ?_
  apply Vector.ext
  intro i hi
  simp [permute,Vector.get]

theorem telescope (F : Equiv.Perm (Fin n) → ℝ) (π : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, (F (Equiv.swap i (path π i.val i) * path π i.val) - F (path π i.val)) =
      F 1 - F π := by
  simp_rw [← step]
  rw [← Finset.sum_range (fun i ↦ F (path π (i+1)) - F (path π i)),
    Finset.sum_range_sub (fun i ↦ F (path π i)),finish,path]

variable (χ : ProbComp (ZMod q)) (D : Observer g n p)

noncomputable def acceptance (π : Equiv.Perm (Fin n)) :=
  score (real g n p χ) (fun X ↦ D (permute g p π X))

noncomputable def changeAt (π : Equiv.Perm (Fin n)) (i : Fin n) :=
  acceptance g p χ D (path π (i.val+1)) - acceptance g p χ D (path π i.val)

theorem average [NeZero n] :
    difference χ g p D =
      (n : ℝ) * 𝔼 π : Equiv.Perm (Fin n), 𝔼 i : Fin n, changeAt g p χ D π i := by
  let _ := Internal.Shuffle.permSampler n
  rw [difference,mixed,Square.mix_score,Finset.mul_expect,
    ← Finset.expect_const (Finset.univ_nonempty (α := Equiv.Perm (Fin n)))
      (score (real g n p χ) D),← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun π _ ↦ ?_
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,
    mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n : (n:ℝ) ≠ 0)]
  simp only [changeAt,step]
  rw [telescope]
  simp only [acceptance,one]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Swap
