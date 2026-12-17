import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingProbeFamily

/-! # Splitting binary eigenvectors by column elimination -/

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

omit [DecidableEq I] in
def combineCols (B : Cols) (c : Vec) := ∑ l, c l • B l

def covers (B : Cols) (x : Vec) := ∃ c, combineCols B c = x

def pivot (M : Op) (S : State) (i j : I) : Vec :=
  if M (S.1 j) i = 0 then 0 else S.1 j

def clear (M : Op) (S : State) (i j : I) : State :=
  (fun l ↦ S.1 l - M (S.1 l) i • pivot M S i j,
   fun l ↦ S.2 l + if l = j then M (pivot M S i j) else 0)

omit [DecidableEq I] in
theorem coord (M : Op) (B : Cols) (c : Vec) (i : I) :
    M (combineCols B c) i = ∑ l, c l * M (B l) i := by
  simp [combineCols,map_sum,Finset.sum_apply]

theorem left_update (M : Op) (S : State) (i j : I) (c : Vec) :
    combineCols (clear M S i j).1 c =
      combineCols S.1 c - M (combineCols S.1 c) i • pivot M S i j := by
  rw [coord,Finset.sum_smul]
  simp only [combineCols,clear,smul_sub,Finset.sum_sub_distrib,mul_smul]

def apart (S : State) := ∀ l, S.1 l = 0 ∨ S.2 l = 0

theorem right_update (M : Op) (S : State) (i j : I) (hs : apart S)
    (c : Vec) (a : K₂) :
    ∃ d, combineCols (clear M S i j).2 d = combineCols S.2 c + a • M (pivot M S i j) := by
  by_cases h : M (S.1 j) i = 0
  · exact ⟨c,by simp [clear,pivot,h]⟩
  have hz : S.2 j = 0 := (hs j).resolve_left (fun e ↦ h (by simp [e]))
  let d := Function.update c j a
  refine ⟨d,?_⟩
  have he (l : I) : d l • (clear M S i j).2 l =
      c l • S.2 l + if l = j then a • M (pivot M S i j) else 0 := by
    by_cases hl : l = j
    · subst l; simp [d,clear,hz]
    simp [d,clear,hl]
  simp only [combineCols,he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem unit_bit (a : K₂) (h : a ≠ 0) : a = 1 := by
  revert h
  exact (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) a

omit [Fintype I] in
theorem left_kill (M : Op) (S : State) (i j : I) (h : M (S.1 j) i ≠ 0) :
    (clear M S i j).1 j = 0 := by
  simp [clear,pivot,unit_bit _ h]

omit [Fintype I] in
theorem clear_apart (M : Op) (S : State) (i j : I) (hs : apart S) :
    apart (clear M S i j) := by
  intro l
  by_cases hl : l = j
  · subst l
    by_cases h : M (S.1 j) i = 0
    · simpa [clear,pivot,h] using hs j
    exact Or.inl (left_kill M S i j h)
  rcases hs l with h|h
  · left; simp [clear,h]
  right; simp [clear,hl,h]

end Eigen

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
