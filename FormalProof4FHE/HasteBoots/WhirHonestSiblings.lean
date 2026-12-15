module
public import FormalProof4FHE.HasteBoots.WhirHonestCompiled

@[expose] public section
/-! Build a compact Merkle multiproof one level at a time. Requested
siblings use each other's digest and consume no auxiliary word. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestSiblings
open NativeRootMessage (Digest)
open WhirMultiProof (group single Entry Group)
noncomputable section

abbrev Layer := ℕ → Digest

def paired (x y : ℕ) := x % 2 = 0 ∧ y = x+1

instance (x y : ℕ) : Decidable (paired x y) := by unfold paired; infer_instance

def parents : List ℕ → List ℕ
  | [] => []
  | [x] => [x/2]
  | x::y::xs => x/2 :: (if paired x y then parents xs else parents (y::xs))

def missing (f : Layer) (x : ℕ) := f (if x%2 = 0 then x+1 else x-1)

def siblings (f : Layer) : List ℕ → List Digest
  | [] => []
  | [x] => [missing f x]
  | x::y::xs => if paired x y then siblings f xs else missing f x :: siblings f (y::xs)

def entry (f : Layer) (x : ℕ) : Entry := (x,f x)
def children (f : Layer) (j : ℕ) : Group := (j,f (2*j),f (2*j+1))

theorem singleton (f : Layer) (x : ℕ) :
    single (entry f x) (missing f x) = children f (x/2) := by
  by_cases h : x%2 = 0
  · simp [single,entry,missing,children,h,show 2*(x/2) = x by omega]
  · simp [single,entry,missing,children,h,show 2*(x/2) = x-1 by omega,
      show x-1+1 = x by omega]

theorem consume (f : Layer) (js : List ℕ) (tail : List Digest) :
    group (js.map (entry f)) (siblings f js ++ tail) =
      some ((parents js).map (children f),tail) := by
  induction js using parents.induct with
  | case1 => rfl
  | case2 x =>
    simp only [siblings,parents,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      group,singleton]
  | case3 x y xs ih₁ ih₂ =>
    by_cases h : paired x y
    · have eq : (x/2,f x,f y) = children f (x/2) := by
        have even := h.1
        rw [children,show 2*(x/2) = x by omega,← h.2]
      simp only [List.map_cons,group,entry,siblings,parents,ite_eq_left h,
        ite_eq_left (show x%2 = 0 ∧ y = x+1 from h)]
      rw [ih₁]
      simp only [Option.map_some,eq]
    · have sub := ih₂
      simp only [List.map_cons] at sub
      simp only [siblings,parents,ite_eq_right h,List.map_cons,List.cons_append,group,
        ite_eq_right (show ¬ ((entry f x).1%2 = 0 ∧ (entry f y).1 = (entry f x).1+1) from h),
        sub,Option.map_some,singleton]

theorem source (js : List ℕ) (j : ℕ) (hj : j ∈ parents js) :
    ∃ i ∈ js, i/2 = j := by
  induction js using parents.induct with
  | case1 => simp [parents] at hj
  | case2 x =>
    exact ⟨x,List.mem_cons_self,(List.mem_singleton.mp hj).symm⟩
  | case3 x y xs ih₁ ih₂ =>
    rw [parents] at hj
    rcases List.mem_cons.mp hj with e|h
    · exact ⟨x,List.mem_cons_self,e.symm⟩
    split at h
    · obtain ⟨i,mem,eq⟩ := ih₁ h
      exact ⟨i,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem),eq⟩
    · obtain ⟨i,mem,eq⟩ := ih₂ h
      exact ⟨i,List.mem_cons_of_mem _ mem,eq⟩

theorem sorted (js : List ℕ) (h : js.Pairwise (· < ·)) : (parents js).Pairwise (· < ·) := by
  induction js using parents.induct with
  | case1 => simp [parents]
  | case2 => simp [parents]
  | case3 x y xs ih₁ ih₂ =>
    obtain ⟨first,more⟩ := List.pairwise_cons.mp h
    have xy := first y List.mem_cons_self
    rw [parents]
    split
    · obtain ⟨second,tail⟩ := List.pairwise_cons.mp more
      refine List.pairwise_cons.mpr ⟨?_,ih₁ tail⟩
      intro j hj
      obtain ⟨i,hi,rfl⟩ := source _ _ hj
      have := second i hi
      omega
    · rename_i hp
      unfold paired at hp
      refine List.pairwise_cons.mpr ⟨?_,ih₂ more⟩
      intro j hj
      obtain ⟨i,hi,rfl⟩ := source _ _ hj
      rcases List.mem_cons.mp hi with rfl|mem
      · omega
      · have := (List.pairwise_cons.mp more).1 i mem
        omega

def Shape (depth : ℕ) (js : List ℕ) :=
  depth ≤ 32 ∧ js ≠ [] ∧ js.Pairwise (· < ·) ∧ ∀ i ∈ js, i < 2^depth

theorem smaller {depth : ℕ} {js : List ℕ} (ok : Shape (depth+1) js) :
    Shape depth (parents js) := by
  obtain ⟨size,ne,order,bound⟩ := ok
  refine ⟨by omega,?_,sorted _ order,?_⟩
  · match js with
    | [] => contradiction
    | [_] => simp [parents]
    | _::_::_ => simp [parents]
  · intro j mem
    obtain ⟨i,hi,rfl⟩ := source _ _ mem
    have lt := bound i hi
    rw [pow_succ] at lt
    omega

theorem last {js : List ℕ} (ok : Shape 0 js) : js = [0] := by
  obtain ⟨_,ne,order,bound⟩ := ok
  match js with
  | [] => contradiction
  | [x] =>
    have := bound x List.mem_cons_self
    rw [show x = 0 by omega]
  | x::y::xs =>
    have lt := (List.pairwise_cons.mp order).1 y List.mem_cons_self
    have := bound y (by simp)
    omega

end
end FormalProof4FHE.HasteBoots.WhirHonestSiblings
