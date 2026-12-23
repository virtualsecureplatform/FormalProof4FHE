import FormalProof4FHE.LWE.GSWOneCircularFamily

/-! # One fixed pair suffices for the entire stored key

The permutation acts on the hidden bits and the helper mask together.
The public algorithm only reorders the mask and undoes the permutation
on the returned linear coefficients. It never needs the hidden bits. -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Pair
open Reduction Product GSWSampling

variable {q n r : ℕ} [NeZero q]

abbrev Solver (q n r : ℕ) := BatchTranscript (ZMod q) n r → Term q n

def move (u v i j : Fin n) : Equiv.Perm (Fin n) :=
  (Equiv.swap v (Equiv.swap u i j)).trans (Equiv.swap u i)

theorem move_apply (u v i j : Fin n) (hu : u ≠ v) (hi : i ≠ j) :
    move u v i j u = i ∧ move u v i j v = j := by
  have hn : u ≠ Equiv.swap u i j := by
    intro h
    have := congrArg (Equiv.swap u i) h
    simp at this
    exact hi this
  simp [move, Equiv.swap_apply_of_ne_of_ne hu hn]

variable (σ : Equiv.Perm (Fin n))

def rows : Equiv.Perm (Matrix (Fin n) (Fin r) (ZMod q)) where
  toFun A := Matrix.of fun i ↦ A (σ i)
  invFun A := Matrix.of fun i ↦ A (σ.symm i)
  left_inv A := by ext i j; simp
  right_inv A := by ext i j; simp

def act (X : BatchTranscript (ZMod q) n r) : BatchTranscript (ZMod q) n r :=
  (rows σ X.1, X.2)

def pull (h : Term q n) : Term q n := (h.1 ∘ σ.symm, h.2)

omit [NeZero q] in
theorem pull_value (s : Fin n → ZMod q) (h : Term q n) :
    value s (pull σ h) = value (s ∘ σ) h := by
  unfold value dotProduct
  rw [← Equiv.sum_comp σ (fun i ↦ s i * (pull σ h).1 i)]
  simp [pull]

omit [NeZero q] in
theorem mask_eq (bits : Fin n → Bool) (A : Matrix (Fin n) (Fin r) (ZMod q)) :
    vecMul (GSWSelfKey.binaryEmbed (bits ∘ σ)) (rows σ A) =
    vecMul (GSWSelfKey.binaryEmbed bits) A := by
  funext j
  exact Equiv.sum_comp σ (fun i ↦ GSWSelfKey.binaryEmbed bits i * A i j)

def instanceDraw (n r : ℕ) (χ : ProbComp (ZMod q)) :
    ProbComp ((Fin n → Bool) × BatchTranscript (ZMod q) n r) := do
  let bits ← $ᵗ (Fin n → Bool)
  let A ← $ᵗ Matrix (Fin n) (Fin r) (ZMod q)
  let e ← ProbComp.sampleIID r χ
  return (bits, A, vecMul (GSWSelfKey.binaryEmbed bits) A + e)

def project {m : ℕ} (t : Tape q n r m) := (t.1 ∘ σ, act σ t.2.1)

theorem project_law (χ : ProbComp (ZMod q)) (r m : ℕ) :
    evalDist (project σ <$> tapes χ n r m) = evalDist (instanceDraw n r χ) := by
  let perm : Equiv.Perm (Fin n → Bool) := Equiv.arrowCongr σ.symm (Equiv.refl Bool)
  simp only [tapes, aux, instanceDraw, map_eq_bind_pure_comp, Function.comp_def,
    bind_assoc, pure_bind]
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross perm perm.bijective]
  refine evalDist_bind_congr' _ fun bits ↦ ?_
  let E := rows (q := q) (r := r) σ
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  refine evalDist_bind_congr' _ fun e ↦ ?_
  change _ = evalDist (pure (bits ∘ σ, rows σ A,
    vecMul (GSWSelfKey.binaryEmbed (bits ∘ σ)) (rows σ A) + e))
  rw [mask_eq]
  simp only [project, act]
  exact SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp) _

variable (u v : Fin n) (S : Solver q n r)

def expand : Builder q n r :=
  fun X i j ↦ pull (move u v i j) (S (act (move u v i j) X))

def fails (a T : ℕ) (x : (Fin n → Bool) × BatchTranscript (ZMod q) n r) : Prop :=
  T < (LatticeCrypto.centeredRepr
    (value (GSWSelfKey.binaryEmbed x.1) (S x.2) +
      2 ^ a * GSWSelfKey.binaryEmbed x.1 u * GSWSelfKey.binaryEmbed x.1 v)).natAbs

theorem joint_le (hu : u ≠ v) (g : GSWGadget.Parameters q) (p a T : ℕ)
    (χ : ProbComp (ZMod q)) :
    Pr[miss g p a (expand u v S) T | tapes χ n r (errorCount g n p)] ≤
      ((n * (n - 1) : ℕ) : ℝ≥0∞) * Pr[fails u v S a T | instanceDraw n r χ] := by
  apply miss_le
  intro i j hi
  let τ := move u v i j
  have h := project_law τ χ r (errorCount g n p)
  have he := probEvent_congr' (p := fails u v S a T) (q := fails u v S a T)
    (fun _ _ ↦ Iff.rfl) h
  rw [← he, probEvent_map]
  apply probEvent_mono''
  intro t
  obtain ⟨h₁, h₂⟩ := move_apply u v i j hu hi
  simp only [fails, expand, project, pull_value, τ, GSWSelfKey.binaryEmbed,
    Function.comp_apply, h₁, h₂]
  exact id

end FormalProof4FHE.LWE.GSWOneCircular.Pair
