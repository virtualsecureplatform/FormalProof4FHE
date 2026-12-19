module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionInsert

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionPath

open WhirHonestSiblings (Layer Shape paired parents siblings missing smaller last)
open WhirHonestTree (path rise)
open InputIndexedOracle (World)
noncomputable section

def neighbor (x : ℕ) := if x % 2 = 0 then x+1 else x-1

def gaps : List ℕ → List ℕ
  | [] => []
  | [x] => [neighbor x]
  | x::y::xs => if paired x y then gaps xs else neighbor x :: gaps (y::xs)

theorem content (f : Layer) (js : List ℕ) : (gaps js).map f = siblings f js := by
  induction js using parents.induct with
  | case1 => rfl
  | case2 x => rfl
  | case3 x y xs tail rest =>
    rw [gaps,siblings]
    split
    · exact tail
    · rw [List.map_cons,rest]; rfl

theorem widths (js : List ℕ) :
    (parents js).length ≤ js.length ∧
    js.length+(gaps js).length = 2*(parents js).length := by
  induction js using parents.induct with
  | case1 => exact ⟨le_rfl,rfl⟩
  | case2 x => exact ⟨le_rfl,rfl⟩
  | case3 x y xs tail rest =>
    rw [gaps,parents]
    simp only [List.length_cons] at rest
    split <;> simp only [List.length_cons] <;> omega

theorem missingSource (js : List ℕ) (i : ℕ) (h : i ∈ gaps js) : ∃ x ∈ js, i = neighbor x := by
  induction js using parents.induct with
  | case1 => contradiction
  | case2 x => exact ⟨x,List.mem_cons_self,List.mem_singleton.mp h⟩
  | case3 x y xs tail rest =>
    rw [gaps] at h
    split at h
    · obtain ⟨a,mem,rfl⟩ := tail h
      exact ⟨a,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem),rfl⟩
    · rcases List.mem_cons.mp h with eq | mem
      · exact ⟨x,List.mem_cons_self,eq⟩
      obtain ⟨a,ha,rfl⟩ := rest mem
      exact ⟨a,List.mem_cons_of_mem _ ha,rfl⟩

theorem missingBound {h : ℕ} {js : List ℕ} (ok : Shape (h+1) js) :
    ∀ i ∈ gaps js, i < 2^(h+1) := by
  intro i hi
  obtain ⟨a,ha,rfl⟩ := missingSource js i hi
  have lt := ok.2.2.2 a ha
  rw [pow_succ] at lt ⊢
  unfold neighbor
  split <;> omega

def plan : ℕ → List ℕ → List (List ℕ)
  | 0,_ => []
  | h+1,js => gaps js :: plan h (parents js)

def visits : ℕ → List ℕ → ℕ
  | 0,_ => 0
  | h+1,js => (parents js).length + visits h (parents js)

theorem planLength (h : ℕ) (js : List ℕ) : (plan h js).length = h := by
  induction h generalizing js <;> simp_all [plan]

theorem exactShape {h : ℕ} {js : List ℕ} (ok : Shape h js) :
    (plan h js).flatten.length + js.length = visits h js + 1 := by
  induction h generalizing js with
  | zero => rw [last ok]; rfl
  | succ h ih =>
    have next := ih (smaller ok)
    rw [plan,List.flatten_cons,List.length_append,visits]
    have := widths js
    omega

theorem bytes (w : World) (h l : ℕ) (f : Layer) (js : List ℕ) :
    (path w h l f js).length = (plan h js).flatten.length := by
  induction h generalizing l f js with
  | zero => rfl
  | succ h ih =>
    rw [path,plan,List.flatten_cons,List.length_append,List.length_append,
      ← content,List.length_map,ih]

def bound : ℕ → ℕ → ℕ
  | 0,_ => 0
  | h+1,t => min t (2^h) + bound h t

theorem visitBound {h : ℕ} {js : List ℕ} (ok : Shape h js) (t : ℕ) (len : js.length ≤ t) :
    visits h js ≤ bound h t := by
  induction h generalizing js with
  | zero => exact le_rfl
  | succ h ih =>
    have step := smaller ok
    have le := (widths js).1.trans len
    have inc : parents js ⊆ List.range (2^h) := fun i hi => List.mem_range.mpr (step.2.2.2 _ hi)
    have short := step.2.2.1.nodup.length_le_of_subset inc
    rw [List.length_range] at short
    exact Nat.add_le_add (le_min le short) (ih step le)

/-- Repeated indices may shrink the leaf set. Subtracting the original
draw count is still valid after cancelling the first level. -/
theorem pathBound {h : ℕ} {js : List ℕ} (ok : Shape (h+1) js) (t : ℕ) (len : js.length ≤ t) :
    (plan (h+1) js).flatten.length ≤ bound h t + 1 := by
  have small := (widths js).1
  have cap := visitBound (smaller ok) t (small.trans len)
  have eq := exactShape ok
  rw [visits] at eq
  omega

theorem sizes :
    (bound 15 106 = 975 ∧ bound 14 106 + 1 = 870) ∧
    (bound 13 78 = 595 ∧ bound 12 78 + 1 = 518) ∧
    (bound 12 47 = 345 ∧ bound 11 47 + 1 = 299) ∧
    (bound 13 34 = 301 ∧ bound 12 34 + 1 = 268) := by decide

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionPath
