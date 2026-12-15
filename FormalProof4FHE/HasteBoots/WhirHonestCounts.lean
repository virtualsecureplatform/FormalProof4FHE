module
public import FormalProof4FHE.HasteBoots.WhirHonestRepetitions

@[expose] public section
/-! Count logical cells once per request and mask the concatenated
histograms with the auxiliary pad. Inactive cells never contribute. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCounts
open WhirLookupLayout (Key Rep Req heights rep baseAt)
open WhirGoldFour (K)
open WhirOtp (Memory)
open NativeFields (Goldilocks)
open Finset
open scoped Classical
noncomputable section

variable {U : Type} [Fintype U] (xs : List Key)
    (active : Req xs → U → Prop) (pick : Req xs → U → ℕ)

def Fits := ∀ r u, active r u → pick r u < heights xs (rep xs r)

def count (g : Rep xs) (j : ℕ) : Goldilocks :=
  ∑ r, ∑ u, if rep xs r = g ∧ active r u ∧ pick r u = j then 1 else 0

def memory (a tail : Memory) (off i : ℕ) : NativeFields.Goldilocks :=
  if h : i < WhirLookupLayout.length xs then
    let pos := (finSigmaFinEquiv (n := heights xs)).symm ⟨i,h⟩
    a (off+i) + count xs active pick pos.1 pos.2.val
  else tail i

theorem cell (a tail : Memory) (off : ℕ) (g : Rep xs) (j : Fin (heights xs g)) :
    let i := baseAt (heights xs) g + j.val
    memory xs active pick a tail off i - a (off+i) = count xs active pick g j.val := by
  let e := finSigmaFinEquiv (n := heights xs)
  have eq : memory xs active pick a tail off (e ⟨g,j⟩).val - a (off+(e ⟨g,j⟩).val) =
      count xs active pick g j.val := by
    rw [memory,dite_eq_left (show (e ⟨g,j⟩).val < WhirLookupLayout.length xs from (e ⟨g,j⟩).isLt)]
    simp only [Fin.eta,e,Equiv.symm_apply_apply,add_sub_cancel_left]
    exact congrArg (fun p : Σ k, Fin (heights xs k) => count xs active pick g p.2.val)
      (WhirLookupLayout.unpack (heights xs) ⟨g,j⟩)
  simp only [e,finSigmaFinEquiv_apply] at eq
  exact eq

def atIndex (g : Rep xs) (f : Fin (heights xs g) → K) (i : ℕ) :=
  if h : i < heights xs g then f ⟨i,h⟩ else 0

theorem weighted (g : Rep xs) (f : Fin (heights xs g) → K) (fits : Fits xs active pick) :
    (∑ j : Fin (heights xs g), count xs active pick g j.val • f j) =
      ∑ r, if rep xs r = g then
        ∑ u, if active r u then atIndex xs g f (pick r u) else 0
      else 0 := by
  simp only [count,Finset.sum_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  by_cases eq : rep xs r = g
  · rw [ite_eq_left eq,sum_comm]
    apply sum_congr rfl
    intro u _
    by_cases h : active r u
    · have lt : pick r u < heights xs g := eq ▸ fits r u h
      let j : Fin (heights xs g) := ⟨pick r u,lt⟩
      rw [ite_eq_left h,atIndex,dite_eq_left lt,sum_eq_single_of_mem j (mem_univ _)]
      · simp [j,eq,h]
      · intro i _ ne
        have diff : pick r u ≠ i.val := fun e => ne (Fin.ext e.symm)
        simp [diff]
    · simp [h]
  · simp [eq]

end
end FormalProof4FHE.HasteBoots.WhirHonestCounts
