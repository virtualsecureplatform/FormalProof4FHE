module
public import FormalProof4FHE.HasteBoots.HayateTerminalAnswers

@[expose] public section
/-!
# Reconstructing coalesced lookup columns

For every used table there is a retained representative with the
same header commitment. Searching for that representative in the
lookup stage gives equal column numbers for all aliases.
-/
namespace FormalProof4FHE.HasteBoots.HayateFirstSource

open HayateReadRows (Plan)
open HayateStageView (equal)
open HayateStageOrder (selected parts keyParts)
open HayateStageCost (retain)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

variable {r : ℕ} {p : Plan r} {i j m : ℕ}

theorem header : equal p i j = true ↔
    ∃ (a : i < p.count) (b : j < p.count),
      p.layout.commit ⟨i,a⟩ = p.layout.commit ⟨j,b⟩ := by
  by_cases hi : i < p.count <;> by_cases hj : j < p.count <;> simp [equal,hi,hj]

theorem same (h : equal p i j = true) : equal p j i = true := by
  obtain ⟨a,b,e⟩ := header.mp h
  exact header.mpr ⟨b,a,e.symm⟩

theorem through (h : equal p i j = true) (e : equal p j m = true) :
    equal p i m = true := by
  obtain ⟨a,b,f⟩ := header.mp h
  obtain ⟨_,c,g⟩ := header.mp e
  exact header.mpr ⟨a,c,f.trans g⟩

def kept (p : Plan r) (l : List ℕ) := selected true (equal p) l

def pos (p : Plan r) (l : List ℕ) (i : ℕ) :=
  (kept p l).findIdx fun t => equal p t i

theorem representative (l : List ℕ) (used : i ∈ l) (bound : i < p.count) :
    ∃ t ∈ kept p l, equal p t i = true := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases found : ∃ j ∈ l, j < i ∧ equal p j i = true
    · obtain ⟨j,hj,lt,ok⟩ := found
      obtain ⟨t,ht,eq⟩ := ih j lt hj (lt.trans bound)
      exact ⟨t,ht,through eq ok⟩
    refine ⟨i,(retain ..).mpr ⟨used,?_⟩,header.mpr ⟨bound,bound,rfl⟩⟩
    intro _ j hj lt
    exact Bool.eq_false_iff.mpr fun eq => found ⟨j,hj,lt,eq⟩

theorem located (l : List ℕ) (used : i ∈ l) (bound : i < p.count) :
    ∃ t, (kept p l)[pos p l i]? = some t ∧ equal p t i = true := by
  have h : pos p l i < (kept p l).length :=
    List.findIdx_lt_length_of_exists (p := fun t => equal p t i) (representative l used bound)
  exact ⟨_,List.getElem?_eq_getElem h,
    ((List.findIdx_eq (p := fun t => equal p t i) h).mp rfl).1⟩

theorem same_position (l : List ℕ) (h : equal p i j = true) : pos p l i = pos p l j := by
  have test : (fun t => equal p t i) = (fun t => equal p t j) := by
    funext t
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun e => through e h,fun e => through e (same h)⟩
  exact congrArg (fun f => (kept p l).findIdx f) test

theorem unique (l : List ℕ) (hi : i ∈ kept p l) (hj : j ∈ kept p l)
    (h : equal p i j = true) : i = j := by
  obtain ⟨mi,fi⟩ := (retain ..).mp hi
  obtain ⟨mj,fj⟩ := (retain ..).mp hj
  rcases lt_trichotomy i j with lt | eq | lt
  · exact False.elim (Bool.false_ne_true ((fj rfl i mi lt).symm.trans h))
  · exact eq
  exact False.elim (Bool.false_ne_true ((fi rfl j mj lt).symm.trans (same h)))

def count (lift : Bool) := if lift then 18 else 25
def table (lift : Bool) (s : ℕ) :=
  if lift then (if s < 16 then s else s+18) else (if s < 13 then s else s+14)
def ids (lift : Bool) := if lift then parts .fused 1 else keyParts .fused 1

theorem layout (lift : Bool) :
    (List.range (count lift)).map (table lift) = ids lift := by
  cases lift <;> decide

theorem present (lift : Bool) (s : ℕ) (h : s < count lift) :
    table lift s ∈ ids lift := by
  rw [← layout]
  exact List.mem_map.mpr ⟨s,List.mem_range.mpr h,rfl⟩

theorem address (lift : Bool) (s : ℕ) (h : s < count lift)
    (n : p.count = if lift then 36 else 39) :
    ∃ t, (kept p (ids lift))[pos p (ids lift) (table lift s)]? = some t ∧
      equal p t (table lift s) = true := by
  apply located _ (present _ _ h)
  cases lift <;> simp [count,table] at * <;> split <;> omega

end
end FormalProof4FHE.HasteBoots.HayateFirstSource
