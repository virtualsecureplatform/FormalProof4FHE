import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutVertexHard

/-! # Adaptive access to complete incident rows over a free observation -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}



open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)


local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k


/-- A read returns all body words incident to the chosen vertex. -/
inductive VertexTree (k : ℕ) : ℕ → Type where
  | answer {d : ℕ} (S : Set (Secret k)) : VertexTree k d
  | read {d : ℕ} (i : Fin (dimension k))
      (next : (Edge k → ZMod (radixSize k * radixSize k)) → VertexTree k d) : VertexTree k (d+1)

def readVertex (i : Fin N) (X : System k) : NoiseT :=
  fun j ↦ if j.val.1 = i ∨ j.val.2 = i then (X j).2 else 0

def runVertex {d : ℕ} (tree : VertexTree k d) (X : System k) : Set (Secret k) :=
  match tree with
  | .answer S => S
  | .read i next => runVertex (next (readVertex k i X)) X

theorem vertex_trace (tree : VertexTree k d) (X : System k) :
    ∃ U : Finset (Fin N), U.card ≤ d ∧ ∀ Y : System k,
      allIncident k U X Y → runVertex k tree X = runVertex k tree Y := by
  induction tree with
  | answer S => exact ⟨∅,by simp,fun _ _ ↦ rfl⟩
  | read i next ih =>
    obtain ⟨U,hu,h⟩ := ih (readVertex k i X)
    refine ⟨insert i U,(Finset.card_insert_le _ _).trans (Nat.succ_le_succ hu),?_⟩
    intro Y hY
    have he : readVertex k i X = readVertex k i Y := by
      funext j
      unfold readVertex
      split
      · rename_i hj
        rw [hY j (by simp only [Finset.mem_insert]; tauto)]
      rfl
    rw [runVertex,runVertex,← he]
    exact h Y (fun j hj ↦ hY j (hj.imp (Finset.mem_insert_of_mem) (Finset.mem_insert_of_mem)))

/-- The free view can determine the entire tree, with no size bound on this description. -/
def adaptiveVertices (R : Observation k) (d : ℕ) (g : Fin m → System k → Secret k) :=
  ∀ X : System k, ∃ tree : VertexTree k d, ∀ Y : System k, sameObservation k R X Y →
    runVertex k tree Y = Set.range (fun a ↦ g a Y)

theorem adaptive_certificate (R : Observation k) (hr : regularObservation k R)
    (p : ℕ) (hp : 2^d ≤ p) (g : Fin m → System k → Secret k) (hg : adaptiveVertices k R d g)
    (s : Secret k) (e : NoiseT) (A : Coefficients k)
    (h : ∃ a, g a (equations k A s e) = s) : vertexCertificate k R p g s e A := by
  let X := equations k A s e
  obtain ⟨tree,ht⟩ := hg X
  obtain ⟨U,hu,hU⟩ := vertex_trace k tree X
  refine ⟨U,(Nat.pow_le_pow_right (by decide : 0 < 2) hu).trans hp,?_⟩
  intro t ho ha
  change s ∈ Set.range (fun a ↦ g a (vertexRows k A s e t))
  rw [← ht _ ho,← hU _ ha,ht X ⟨fun _ ↦ rfl,fun j ↦ hr.1 j _⟩]
  exact h

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
