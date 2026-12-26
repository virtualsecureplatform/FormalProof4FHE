module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionObserveStable

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionObserveTree
open InputIndexedOracle Filter Topology
open WhirSharedMachine (shared)
open WhirHonestAdaptivePlan (value)
open OracleProgram (Program)
open WhirMultiObserve (Seen)
open scoped Classical
noncomputable section

variable {A B : Type}

open WhirNativeFractionObserveStable (Stable program vector constant stream octets)

open NativeRootMessage (Digest)
open WhirHonestSiblings (Layer parents missing paired children siblings)
open WhirHonestTree (rise top path digest layer)
open WhirMultiProof (node)

variable {f : World → Layer}

theorem up (h : ∀ i, Stable (fun w => f w i)) (l i : ℕ) :
    Stable (fun w => rise w l (f w) i) :=
  ((h (2*i)).both (h (2*i+1))).bind
    (g := fun xs w => digest w (node l i xs)) (fun _ => stream _ _ _)

theorem summit (h : ∀ i, Stable (fun w => f w i)) (depth l : ℕ) :
    Stable (fun w => top w depth l (f w)) := by
  induction depth generalizing f l with
  | zero => exact h 0
  | succ d ih =>
    simp only [top]
    exact ih (f := fun w => rise w (l+1) (f w)) (up h _) _

theorem adjacent (h : ∀ i, Stable (fun w => f w i)) (xs : List ℕ) :
    Stable (fun w => siblings (f w) xs) := by
  induction xs using List.twoStepInduction with
  | nil => exact constant _
  | singleton x => exact (h (if x%2 = 0 then x+1 else x-1)).map (fun d => [d])
  | cons_cons x y xs ih cur =>
    by_cases eq : paired x y
    · simpa only [siblings,ite_eq_left eq] using ih
    · simp only [siblings,ite_eq_right eq]
      exact ((h (if x%2 = 0 then x+1 else x-1)).both (cur y)).map (fun p => p.1 :: p.2)

theorem branchPath (h : ∀ i, Stable (fun w => f w i)) (depth l : ℕ) (js : List ℕ) :
    Stable (fun w => path w depth l (f w) js) := by
  induction depth generalizing f l js with
  | zero => exact constant _
  | succ d ih =>
    simp only [path]
    exact ((adjacent h js).both (ih (f := fun w => rise w (l+1) (f w))
      (up h _) _ (parents js))).map (fun p => p.1 ++ p.2)

theorem root (e : ℕ → A → Input) (vals : ℕ → A) (d : ℕ) :
    Stable (fun w => WhirHonestTree.root w e vals d) :=
  summit (f := fun w => layer w e vals) (fun _ => stream _ _ _) d 0

theorem proof (e : ℕ → A → Input) (vals : ℕ → A) (d : ℕ) (js : List ℕ) :
    Stable (fun w => WhirHonestTree.proof w e vals d js) :=
  branchPath (f := fun w => layer w e vals) (fun _ => stream _ _ _) d 0 js

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionObserveTree
