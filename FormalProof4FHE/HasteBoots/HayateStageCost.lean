module
public import FormalProof4FHE.HasteBoots.HayateStageOrder

@[expose] public section
/-!
# Counting rows with multiplicity

The degree of the outer batch polynomial depends on the ordered
row occurrences. Within one direct lookup, only the first member
of a class of equal commitments is charged.
-/
namespace FormalProof4FHE.HasteBoots.HayateStageCost

open HayateStageOrder
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000

variable {α : Type} {k d : ℕ}

def cost (f : α → ℕ) (l : List α) := (l.map f).sum
def charge (h : ℕ → ℕ) (s : Request) := cost h s.tables
def bill (h : ℕ → ℕ) := cost (charge h)

theorem nil (f : α → ℕ) : cost f [] = 0 := rfl

theorem cons (f : α → ℕ) (a : α) (l : List α) :
    cost f (a :: l) = f a + cost f l := by simp [cost]

theorem append (f : α → ℕ) (l m : List α) :
    cost f (l ++ m) = cost f l + cost f m := by simp [cost]

theorem uniform (f : α → ℕ) (l : List α) (each : ∀ i ∈ l, f i = d) :
    cost f l = l.length*d := by
  induction l with
  | nil => simp [nil]
  | cons a l ih =>
    rw [cons,each a (by simp),ih (fun i h => each i (by simp [h])),
      List.length_cons,Nat.succ_mul,add_comm]

theorem consecutive (h : ℕ → ℕ) (start len : ℕ)
    (each : ∀ i < len, h (start+i) = d) : cost h (block start len) = len*d := by
  unfold block
  rw [uniform (d := d), List.length_map, List.length_range]
  rintro _ hmem
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hmem
  exact each i (List.mem_range.mp hi)

theorem perGate (f : α → ℕ) (parts : ℕ → List α)
    (each : ∀ g < k, cost f (parts g) = d) : cost f (across k parts) = k*d := by
  unfold across
  induction k with
  | zero => simp [nil]
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,append,
      ih (fun g hg => each g (by omega)),each k (by omega),Nat.succ_mul]

theorem retain (solo : Bool) (same : Same) (l : List ℕ) (i : ℕ) :
    i ∈ selected solo same l ↔ i ∈ l ∧
      (solo = true → ∀ j ∈ l, j < i → same j i = false) := by
  cases solo <;> simp [selected]

def Distinct (solo : Bool) (same : Same) (l : List ℕ) : Prop :=
  solo = true → ∀ i ∈ l, ∀ j ∈ l, j < i → same j i = false

theorem unchanged {solo : Bool} {same : Same} {l : List ℕ}
    (ok : Distinct solo same l) : selected solo same l = l := by
  unfold selected
  split
  · rename_i h
    apply List.filter_eq_self.mpr
    intro i hi
    exact (List.mem_filter.mp ((retain true same l i).mpr ⟨hi,fun _ => ok h i hi⟩)).2
  · rfl

theorem filter_le (f : α → ℕ) (p : α → Bool) (l : List α) :
    cost f (l.filter p) ≤ cost f l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    cases h : p a <;> simp only [List.filter_cons,h,Bool.false_eq_true,ite_false,ite_true,
      cons] <;> omega

theorem selected_le (f : ℕ → ℕ) (solo : Bool) (same : Same) (l : List ℕ) :
    cost f (selected solo same l) ≤ cost f l := by
  unfold selected
  split
  · apply filter_le
  · exact le_rfl

end FormalProof4FHE.HasteBoots.HayateStageCost
