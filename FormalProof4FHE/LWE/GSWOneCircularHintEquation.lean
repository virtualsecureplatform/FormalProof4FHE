import FormalProof4FHE.LWE.GSWOneCircularHint
import FormalProof4FHE.LWE.GSWOneCircularFraction

/-! # Guessing one exact integer inner product for all ordered pairs -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Hint
open Product Pair Reduction GSWSampling GSWSelfKey Carry

abbrev Ticket (n E : ℕ) := Fin (2*(n+1+E)+1) × Fin (2*E+1)

def read (N : ℕ) (x : Fin (2*N+1)) : ℤ := x.val - (N:ℤ)

theorem represent {N : ℕ} {x : ℤ} (h : x.natAbs ≤ N) :
    ∃ i, read N i = x := by
  refine ⟨⟨(x+N).toNat, by omega⟩, ?_⟩
  unfold read
  dsimp
  omega

variable {q n r : ℕ} [NeZero q] (l : Fin r) (E : ℕ)
  (H : ℤ → Solver q n r) (u v : Fin n)

def guess (b : Ticket n E) (X : BatchTranscript (ZMod q) n r) :=
  lift (X.2 l) + (q:ℤ) * read (n+1+E) b.1 - read E b.2

def run (b : Ticket n E) : Solver q n r := fun X ↦ H (guess l E b X) X

omit [NeZero q] in
theorem lin_act (σ : Equiv.Perm (Fin n)) (s : Fin n → Bool)
    (X : BatchTranscript (ZMod q) n r) :
    Fraction.lin (s ∘ σ) (act σ X) l = Fraction.lin s X l :=
  Equiv.sum_comp σ (fun i ↦ bit s i * lift (X.1 i l))

def fail (a T : ℕ) (x : (Fin n → Bool) × BatchTranscript (ZMod q) n r) :=
  fails u v (H (Fraction.lin x.1 x.2 l)) a T x

variable (g : GSWGadget.Parameters q) (p a T : ℕ) (χ : ProbComp (ZMod q))

theorem present (hχ : ∀ x ∈ support χ, (LatticeCrypto.centeredRepr x).natAbs ≤ E)
    {m : ℕ} (t : Tape q n r m) (ht : t ∈ support (tapes χ n r m)) :
    ∃ b : Ticket n E, guess l E b t.2.1 = Fraction.lin t.1 t.2.1 l := by
  have he : (error t.1 t.2.1 l).natAbs ≤ E := by
    simp only [tapes, aux, bind_assoc, pure_bind, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff] at ht
    obtain ⟨s, _, A, _, e, he, f, _, rfl⟩ := ht
    simp only [error, Pi.add_apply, add_sub_cancel_left]
    exact hχ _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he l)
  obtain ⟨x,hx⟩ := represent (Fraction.wrap_bound _ _ _ E he)
  obtain ⟨y,hy⟩ := represent he
  refine ⟨(x,y), ?_⟩
  simp only [guess, hx, hy, exact_wraps, numerator, Fraction.lin]
  ring

theorem all_miss (hu : u ≠ v)
    (hχ : ∀ x ∈ support χ, (LatticeCrypto.centeredRepr x).natAbs ≤ E) :
    Pr[fun t ↦ ∀ b, miss g p a (expand u v (run l E H b)) T t |
      tapes χ n r (errorCount g n p)] ≤
    ((n^2:ℕ):ℝ≥0∞) * Pr[fail l H u v a T | instanceDraw n r χ] := by
  let F := fun (ij : Fin n × Fin n) t ↦
    fail l H u v a T (project (m := errorCount g n p) (move u v ij.1 ij.2) t)
  refine le_trans ?_ ((probEvent_exists_finset_le_sum Finset.univ
    (tapes χ n r (errorCount g n p)) F).trans ?_)
  · apply probEvent_mono
    intro t ht h
    obtain ⟨b,hb⟩ := present l E χ hχ t ht
    obtain ⟨i,j,hij,hij'⟩ := h b
    refine ⟨(i,j), Finset.mem_univ _, ?_⟩
    obtain ⟨hi,hj⟩ := move_apply u v i j hu hij
    simp only [F, fail, project, lin_act, fails, expand, pull_value, run,
      show ∀ σ, guess l E b (act σ t.2.1) = Fraction.lin t.1 t.2.1 l from fun _ ↦ hb,
      binaryEmbed, Function.comp_apply, hi, hj] at hij' ⊢
    exact hij'
  · refine le_trans (b := ∑ _ : Fin n × Fin n,
        Pr[fail l H u v a T | instanceDraw n r χ]) (Finset.sum_le_sum fun ij _ ↦ ?_)
        (by simp [sq, nsmul_eq_mul])
    have he := probEvent_congr' (p := fail l H u v a T) (q := fail l H u v a T)
      (fun _ _ ↦ Iff.rfl) (project_law (move u v ij.1 ij.2) χ r (errorCount g n p))
    rw [probEvent_map] at he
    exact he.le

end FormalProof4FHE.LWE.GSWOneCircular.Hint
