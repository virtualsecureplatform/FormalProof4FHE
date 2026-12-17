import FormalProof4FHE.LWE.GSWOneCircularWeakCompilerFamily

/-! # Charging one fixed-pair approximation failure per unordered pair -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.WeakCompiler
open Product Pair Reduction GSWSampling GSWSelfKey

variable {q n r : ℕ} [NeZero q] (u v : Fin n) (S : Solver q n r)

def ordered : Builder q n r :=
  fun X i j ↦ expand u v S X (min i j) (max i j)

theorem joint_le (hu : u ≠ v) (g : GSWGadget.Parameters q) (p a T : ℕ)
    (χ : ProbComp (ZMod q)) :
    Pr[miss g p a (ordered u v S) T | tapes χ n r (errorCount g n p)] ≤
      ((n.choose 2 : ℕ) : ℝ≥0∞) * Pr[fails u v S a T | instanceDraw n r χ] := by
  classical
  let s := tapes χ n r (errorCount g n p)
  let event := fun i j (t : Tape q n r (errorCount g n p)) ↦
    T < (LatticeCrypto.centeredRepr
      (value (binaryEmbed t.1) (expand u v S t.2.1 i j) +
        2 ^ a * binaryEmbed t.1 i * binaryEmbed t.1 j)).natAbs
  let idx := fun c : Triangle.Index n ↦ (Triangle.covers c).choose
  let nxt := fun c : Triangle.Index n ↦ (Triangle.covers c).choose_spec.choose
  have spec (c : Triangle.Index n) : ∃ h : idx c < nxt c, Triangle.rank (idx c) (nxt c) h = c :=
    (Triangle.covers c).choose_spec.choose_spec
  let F := fun c ↦ event (idx c) (nxt c)
  refine le_trans ?_ ((probEvent_exists_finset_le_sum Finset.univ s F).trans ?_)
  · apply probEvent_mono''
    rintro t ⟨i, j, hij, he⟩
    have hl : min i j < max i j := by
      rcases lt_or_gt_of_ne hij with h|h
      · simpa [min_eq_left h.le, max_eq_right h.le] using h
      · simpa [min_eq_right h.le, max_eq_left h.le] using h
    let c := Triangle.rank (min i j) (max i j) hl
    obtain ⟨hc, hh⟩ := spec c
    obtain ⟨hi,hj⟩ := Triangle.unique hc hl hh
    refine ⟨c, Finset.mem_univ _, ?_⟩
    unfold F event
    rw [hi, hj]
    unfold ordered at he
    rcases lt_or_gt_of_ne hij with h|h
    · simpa [min_eq_left h.le, max_eq_right h.le] using he
    · simpa [min_eq_right h.le, max_eq_left h.le, mul_right_comm _ (binaryEmbed t.1 i)
        (binaryEmbed t.1 j)] using he
  refine le_trans (b := ∑ _ : Triangle.Index n, Pr[fails u v S a T | instanceDraw n r χ])
    (Finset.sum_le_sum fun c _ ↦ ?_) (by simp [nsmul_eq_mul])
  have hi := (spec c).choose.ne
  let τ := move u v (idx c) (nxt c)
  have h := project_law τ χ r (errorCount g n p)
  have he := probEvent_congr' (p := fails u v S a T) (q := fails u v S a T)
    (fun _ _ ↦ Iff.rfl) h
  rw [← he, probEvent_map]
  apply probEvent_mono''
  intro t
  obtain ⟨h₁, h₂⟩ := move_apply u v _ _ hu hi
  simp only [F, event, fails, expand, project, pull_value, τ, binaryEmbed,
    Function.comp_apply, h₁, h₂]
  exact id

end FormalProof4FHE.LWE.GSWOneCircular.WeakCompiler
