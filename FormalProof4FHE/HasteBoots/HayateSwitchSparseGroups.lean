module
public import FormalProof4FHE.HasteBoots.HayateSwitchSparseInvariant

@[expose] public section
/-! A bounded traversal of one level. The continuation gets exactly
the groups and remaining siblings of the recursive specification.
An exhausted sibling stream needs no continuation. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open InputIndexedOracle (Byte Input)
open NativeRootMessage (Digest)
open WhirMultiProof (Raw Pair Entry Group node single group)
open TranscriptFrame (littleEndian)
open Wire

namespace Merkle
variable {n d width : ℕ}


abbrev Groups := Option (List Group × List Digest)

def complete (gs : List Group) (xs : List Entry) (aux : List Digest) : Groups :=
  (group xs aux).map fun r => (gs ++ r.1,r.2)

def More (fn : Hashing) (row : Row) (n : ℕ) (want : Option (List Input)) : Groups → Prop
  | none => want = none
  | some (gs,aux) => ∀ w : Walk, w.row = row → w.aux = aux → LiveRow w gs [] →
      Total fn (w.frame 59) n (outcome want)

def Traverse (fn : Hashing) (n : ℕ) (want : Option (List Input)) (xs : List Entry) : Prop :=
  ∀ (w : Walk) (gs : List Group), LiveRow w gs xs →
    More fn w.row n want (complete gs xs w.aux) →
    Total fn (w.frame 59) (33 * xs.length + n) (outcome want)

variable {fn : Hashing} {xs : List Entry} {x y : Entry} {want : Option (List Input)}

theorem unpaired (gs : List Group) (aux : List Digest)
    (miss : ¬(x.1 % 2 = 0 ∧ xs.head?.map Prod.fst = some (x.1+1))) :
    complete gs (x::xs) aux = match aux with
    | [] => none
    | s::ss => complete (gs ++ [single x s]) xs ss := by
  cases xs with
  | nil => cases aux <;> simp [complete,group]
  | cons y ys =>
    have no : ¬(x.1 % 2 = 0 ∧ y.1 = x.1+1) := by simpa using miss
    cases aux <;> simp [complete,group,no,Function.comp_def]

theorem together (gs : List Group) (aux : List Digest)
    (hit : x.1 % 2 = 0 ∧ y.1 = x.1+1) :
    complete gs (x::y::xs) aux = complete (gs ++ [(x.1/2,x.2,y.2)]) xs aux := by
  cases aux <;> simp [complete,group,hit.1,hit.2,Function.comp_def]

theorem empty_level : Traverse fn n want [] := by
  intro w gs h more
  simp only [complete,group,Option.map_some,List.append_nil,More] at more
  simpa using more w rfl rfl h

theorem one_parent (ih : Traverse fn n want xs)
    (miss : ¬(x.1 % 2 = 0 ∧ xs.head?.map Prod.fst = some (x.1+1))) :
    Traverse fn n want (x::xs) := by
  intro w gs h more
  have fit := h.head.2.2.2
  obtain ⟨k,hk,step⟩ := pair_absent fn w.inc x fit (by rw [h.skip.peek]; exact miss)
  have beginPath := (h.read fn).trans step
  rw [unpaired _ _ miss] at more
  rw [List.length_cons]
  have room : w.us.length < w.row.n := by rw [h.count]; exact lt_of_le_of_lt h.gap h.head.1
  cases aux : w.aux with
  | nil =>
    rw [aux] at more
    have no : want = none := more
    rw [no]
    have eq : w.inc.withAux [] = w.inc := by rw [← aux]; rfl
    have endPath := missing fn w.inc x
    rw [eq] at endPath
    exact endPath.after beginPath (by omega)
  | cons s ss =>
    rw [aux] at more
    have eq : w.inc.withAux (s::ss) = w.inc := by rw [← aux]; rfl
    have path := auxiliary fn w.inc x s ss
    rw [eq] at path
    have out := emit_parent fn (w.inc.withAux ss) x.1 (single x s).2 room fit
    exact (ih _ _ (h.one s ss) more).after ((beginPath.trans path).trans out) (by omega)

theorem paired_children (ih : Traverse fn n want xs) (hit : x.1 % 2 = 0 ∧ y.1 = x.1+1) :
    Traverse fn n want (x::y::xs) := by
  intro w gs h more
  have fit := h.head.2.2.2
  have next := h.skip.head
  have choose := pair_found fn w.inc x fit (by rw [h.skip.peek]; simpa using hit)
  have read := neighbor fn w.inc x y next.2.2.1 (lt_of_le_of_lt next.1 h.skip.fits)
  have room : w.us.length < w.row.n := by rw [h.count]; exact lt_of_le_of_lt h.gap h.head.1
  have out := emit_parent fn w.inc.inc x.1 (x.2,y.2) room fit
  rw [together _ _ hit] at more
  exact (ih _ _ h.two more).after ((((h.read fn).trans choose).trans read).trans out)
    (by simp only [List.length_cons]; omega)

theorem traverse (fn : Hashing) (n : ℕ) (want : Option (List Input)) (xs : List Entry) :
    Traverse fn n want xs := by
  induction xs using List.twoStepInduction with
  | nil => exact empty_level
  | singleton x => exact one_parent empty_level (by simp)
  | cons_cons x y xs two one =>
    by_cases hit : x.1 % 2 = 0 ∧ y.1 = x.1+1
    · exact paired_children two hit
    · exact one_parent (one y) (by simpa using hit)

end Merkle

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
