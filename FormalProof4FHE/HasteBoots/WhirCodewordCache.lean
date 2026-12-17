module
public import Mathlib.Data.List.Basic

@[expose] public section

namespace FormalProof4FHE.HasteBoots.WhirCodewordCache

variable {A B C : Type}

/-- Take the next table's physical rows from the flat codeword stream. -/
def distribute : List Nat → List B → List (List B)
  | [], _ => []
  | n :: ns, words => words.take n :: distribute ns (words.drop n)

/-- The row can include a masking tail. The encoder sees the very same input
used at commitment, with no fresh randomness at opening. -/
theorem distribute_map (encode : A → B) (tables : List (List A)) :
    distribute (tables.map List.length) (tables.flatten.map encode) =
      tables.map (List.map encode) := by
  induction tables with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.flatten_cons, List.map_append, distribute]
    rw [← List.length_map (f := encode) (as := t), List.take_left, List.drop_left, ih]

/-- Reading any ordered collection of columns after caching gives exactly
the same per-table responses as re-encoding each row on demand. -/
theorem openings (encode : A → B) (read : B → C) (tables : List (List A)) :
    (distribute (tables.map List.length) (tables.flatten.map encode)).map (List.map read) =
      tables.map (List.map (read ∘ encode)) := by
  rw [distribute_map, List.map_map]
  congr 1
  funext t
  exact List.map_map

end FormalProof4FHE.HasteBoots.WhirCodewordCache
