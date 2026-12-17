import FormalProof4FHE.LWE.GSWOneCircularPairConstant
import FormalProof4FHE.LWE.ParallelBatch

/-! # Independent fixed-pair trials from a conventional shared-secret batch -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Pair.Refresh
open Product GSWSelfKey Prediction Tangent Restriction ParallelBatch

variable {q n r : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (s : Bits n)

def slice (b r : ℕ) (X : BatchTranscript (ZMod q) n (b*r)) (i : Fin b) :=
  let Y := transcriptEquiv (ZMod q) n b r X
  (Y.1 i, Y.2 i)

theorem iid (b r : ℕ) :
    evalDist (slice b r <$> Twin.fixed χ (b*r) s) =
      evalDist (ProbComp.sampleIID b (Twin.fixed χ r s)) := by
  let Z := (Equiv.arrowProdEquivProdArrow (Fin b) (fun _ ↦ Masks q n r)
    (fun _ ↦ Fin r → ZMod q)).symm
  have he := evalDist_map_eq_of_evalDist_eq
    (real_evalDist n b r (pure s) binaryEmbed χ) Z
  simp only [LearningWithErrors.distr, embeddedBatchProblem, problem, map_eq_bind_pure_comp,
    Function.comp_def, bind_assoc, pure_bind] at he
  simp only [Twin.fixed, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  refine he.trans ?_
  let G := fun (_ : Fin b) (x : BatchTranscript (ZMod q) n r) ↦
    (x.1, vecMul (binaryEmbed s) x.1 + x.2)
  have hz := evalDist_map_eq_of_evalDist_eq (FiniteProduct.evalDist_fin_mOfFn_zip b
    (fun _ ↦ $ᵗ Masks q n r) (fun _ ↦ ProbComp.sampleIID r χ)) (fun x i ↦ G i (x i))
  conv_rhs at hz => rw [FiniteProduct.map_fin_mOfFn b _ G]
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at hz
  exact hz

variable (u v : Fin n) (a T : ℕ) (S : Solver q n r)
local notation "N" => n.choose 2
local notation "Batch" => BatchTranscript (ZMod q) n (n.choose 2 * (1+r))

def one (i : Triangle.Index n) (X : BatchTranscript (ZMod q) n (1+r)) :=
  expand u v (seeded u v a S) X (Half.pair i).1 (Half.pair i).2

def success (i : Triangle.Index n) (X : BatchTranscript (ZMod q) n (1+r)) :=
  pass s a T (Half.pair i).1 (Half.pair i).2 (one u v a S i X)

def allPass (X : Batch) := ∀ i, success s u v a T S i (slice N (1+r) X i)

theorem independent (hq : 2 ∣ q) (hu : u ≠ v) :
    Pr[allPass s u v a T S | Twin.fixed χ (N * (1+r)) s] = rate χ u v a T S ^ N := by
  let P := fun X : Triangle.Index n → BatchTranscript (ZMod q) n (1+r) ↦ ∀ i, success s u v a T S i (X i)
  have hh := probEvent_congr' (p := P) (q := P) (fun _ _ ↦ Iff.rfl) (iid χ s N (1+r))
  rw [probEvent_map] at hh
  refine hh.trans ?_
  refine (FiniteProduct.probEvent_fin_mOfFn_forall N (fun _ ↦ Twin.fixed χ (1+r) s)
    (success s u v a T S)).trans ?_
  have hp (i : Triangle.Index n) :
      Pr[success s u v a T S i | Twin.fixed χ (1+r) s] = rate χ u v a T S := by
    obtain ⟨x,y,h,rfl⟩ := Triangle.covers i
    unfold success one
    rw [Half.pair_rank]
    exact at_pair hq χ s u v a T S hu x y h.ne
  simp [hp]

end FormalProof4FHE.LWE.GSWOneCircular.Pair.Refresh
