import FormalProof4FHE.LWE.GSWOneCircularHintLineWeights

/-! # A one-column proposal whose pivot has a different grid weight -/

namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank.Project.Rescale.Example
open Mixed.Normal
open scoped FormalProof4FHE

def X : BatchTranscript (ZMod 4096) 2 1 :=
  (Matrix.of fun i _ ↦ if i = 0 then 1 else 128, 0)

def proposal : Data 2 1 := ⟨fun _ ↦ ⟨1,0⟩,0⟩

theorem misses : 4096 * 128 < Project.objective X proposal 0 1 1024 0 0 1 := by
  have h : (pairError X proposal 0 1 1024 0 1).natAbs = 4096 * 768 := by decide +kernel
  unfold objective
  simp only [Fin.sum_univ_two]
  omega

theorem succeeds :
    Project.objective X (Rescale.choose X proposal 0 1 1024 0 0 16 1) 0 1 1024 0 0 1 ≤
      4096 * 128 := by
  have h : score X proposal 0 1 256 1 ≤ 4096 * 4 := by
    unfold score
    simp only [Fin.sum_univ_two]
    decide +kernel
  refine (convert_weight X proposal 0 1 1024 0 0 16 1 (by decide) (by decide)
    4 256 (by decide) (by decide +kernel)).trans ?_
  exact (Nat.mul_le_mul_left 16 ((objective_le _ _ _ _ _ _ _ _).trans h)).trans (by decide)

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank.Project.Rescale.Example
