import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingEigenSurvive

/-! # Enumerating every joint binary eigenvalue vector with one slot per dimension -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding

namespace Eigen
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "K₂" => ZMod 2
local notation "Vec" => I → K₂
local notation "Op" => (I → K₂) →ₗ[K₂] (I → K₂)
local notation "Cols" => I → I → K₂
local notation "State" => (I → I → K₂) × (I → I → K₂)

variable {J : Type} [DecidableEq J]
variable (M : J → (I → ZMod 2) →ₗ[ZMod 2] (I → ZMod 2))

noncomputable def branch (B : Cols) (j : I) (i : J) : Bool :=
  decide ((divideCols (M i) B).2 j ≠ 0)

noncomputable def traceBit (j : I) (o : J) : List J → (I → I → ZMod 2) → Bool
  | [], _ => false
  | i :: L, B =>
    if i = o then branch M B j i
    else traceBit j o L (side (divideCols (M i) B) (branch M B j i))

theorem trace_correct (L : List J) (B : Cols) (x : Vec) (hx : x ≠ 0)
    (s : J → Bool) (h : covers B x) (he : ∀ i, M i x = if s i then x else 0) :
    ∃ j, B j ≠ 0 ∧ ∀ o ∈ L, traceBit M j o L B = s o := by
  induction L generalizing B with
  | nil =>
    suffices ∃ j, B j ≠ 0 by
      obtain ⟨j,hj⟩ := this
      exact ⟨j,hj,by simp⟩
    by_contra! hb
    obtain ⟨c,hc⟩ := h
    exact hx (hc.symm.trans (by simp [combineCols,hb]))
  | cons i L ih =>
    obtain ⟨j,hj,hu⟩ := ih _ (divide_covers (M i) B x (s i) h (he i))
    obtain ⟨hv,hb⟩ := surviving (M i) B j (s i) hj
    change branch M B j i = s i at hb
    refine ⟨j,hv,?_⟩
    intro o ho
    rw [traceBit,hb]
    split
    · next heq => rw [heq]
    · next hne => exact hu o ((List.mem_cons.mp ho).resolve_left (Ne.symm hne))

def units (I : Type) [DecidableEq I] (j i : I) : ZMod 2 := if i = j then 1 else 0

theorem units_cover (x : Vec) : covers (units I) x := by
  refine ⟨x,?_⟩
  funext i
  simp [combineCols,Finset.sum_apply,units]

variable [Fintype J]

noncomputable def enumerate (j : I) (o : J) := traceBit M j o (indices J) (units I)

theorem enumerate_correct (x : Vec) (hx : x ≠ 0) (s : J → Bool)
    (he : ∀ i, M i x = if s i then x else 0) :
    ∃ j, enumerate M j = s := by
  obtain ⟨j,_,hj⟩ := trace_correct M (indices J) _ x hx s (units_cover x) he
  exact ⟨j,funext fun i ↦ hj i (indices_mem i)⟩

end Eigen

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
