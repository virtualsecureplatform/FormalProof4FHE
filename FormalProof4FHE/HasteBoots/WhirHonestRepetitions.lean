module
public import FormalProof4FHE.HasteBoots.WhirHonestRegistered

@[expose] public section
/-! Each challenge of a shared table sees exactly one repetition of
each request for that table. Counts therefore use requests once. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestRepetitions
open WhirLookupLayout (Key Rep Req requests repetitions rep count slots assignment repeatIndex)
open WhirGoldFour (K)
open Finset
noncomputable section

variable (xs : List Key)

def group (g : Fin (count xs)) := ((finSigmaFinEquiv (n := repetitions xs)).symm g).1

def request (i : Fin (slots xs)) := ((finSigmaFinEquiv (n := requests xs)).symm i).1

theorem assigned (i : Fin (slots xs)) :
    group xs (assignment xs i) = rep xs (request xs i) := by
  simp only [group,assignment,request,Equiv.symm_apply_apply]

theorem width (r : Req xs) : requests xs r = repetitions xs (rep xs r) := by
  rw [requests,repetitions,WhirLookupLayout.matched]

def atRep (r : Req xs) (j : Fin (requests xs r)) :=
  finSigmaFinEquiv (n := repetitions xs) ⟨rep xs r,repeatIndex xs r j⟩

theorem unique (r : Req xs) (g : Fin (count xs)) (h : rep xs r = group xs g) :
    ∃! j, atRep xs r j = g := by
  obtain ⟨⟨k,u⟩,rfl⟩ := (finSigmaFinEquiv (n := repetitions xs)).surjective g
  simp only [group,Equiv.symm_apply_apply] at h
  subst k
  let j : Fin (requests xs r) := ⟨u.val,by rw [width]; exact u.isLt⟩
  have eq : repeatIndex xs r j = u := Fin.ext rfl
  refine ⟨j,congrArg (fun t => finSigmaFinEquiv (n := repetitions xs) ⟨rep xs r,t⟩) eq,?_⟩
  intro i hi
  have same := (finSigmaFinEquiv (n := repetitions xs)).injective hi
  exact Fin.ext (congrArg (fun p : Σ k, Fin (repetitions xs k) => p.2.val) same)

theorem contribution (r : Req xs) (g : Fin (count xs)) (x : K) :
    (∑ j, if atRep xs r j = g then x else 0) =
      if rep xs r = group xs g then x else 0 := by
  split
  next h =>
    obtain ⟨j,hj,only⟩ := unique xs r g h
    rw [sum_eq_single_of_mem j (mem_univ _),ite_eq_left hj]
    intro i _ ne
    exact ite_eq_right (fun eq => ne (only i eq))
  next h =>
    apply sum_eq_zero
    intro i _
    apply ite_eq_right
    intro eq
    apply h
    rw [← eq,group,atRep,Equiv.symm_apply_apply]

theorem regroup (g : Fin (count xs)) (f : Req xs → K) :
    (∑ i : Fin (slots xs), if assignment xs i = g then f (request xs i) else 0) =
      ∑ r, if rep xs r = group xs g then f r else 0 := by
  rw [← (finSigmaFinEquiv (n := requests xs)).sum_comp
    (fun i => if assignment xs i = g then f (request xs i) else 0),Fintype.sum_sigma]
  apply sum_congr rfl
  intro r _
  have cell (j : Fin (requests xs r)) :
      assignment xs (finSigmaFinEquiv (n := requests xs) ⟨r,j⟩) = atRep xs r j := by
    unfold assignment
    rw [WhirLookupLayout.unpack (requests xs) ⟨r,j⟩]
    rfl
  simp only [cell,request,Equiv.symm_apply_apply]
  exact contribution xs r g (f r)

end
end FormalProof4FHE.HasteBoots.WhirHonestRepetitions
