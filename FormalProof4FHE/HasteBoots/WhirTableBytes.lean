module
public import FormalProof4FHE.HasteBoots.WhirSlotFlatten
public import FormalProof4FHE.HasteBoots.WhirTableRows

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirTableBytes
open WhirTableSlots (Tables Valid count table)
open WhirTableRows (group height concatenate select)
open WhirLiftCache (Block column)
open WhirMultiProof (Raw raw array)
open TranscriptFrame (littleEndian)
open NativeTranscript (utf8)
noncomputable section

variable {n cap : ℕ} (a : Tables n) (ok : Valid a cap)
    (values : ∀ i, ℕ → Block (a.rows i) 1)

def flat (i : Fin n) (b : ℕ) :=
  (List.ofFn fun s : Fin (count a i) =>
    (List.ofFn (values (table a ok i s) b)).flatMap List.ofFn).flatten

theorem ordered (i : Fin n) (b : ℕ) :
    List.ofFn (concatenate a ok values i b) =
      (List.ofFn fun s : Fin (count a i) => List.ofFn (values (table a ok i s) b)).flatten :=
  WhirSlotFlatten.flatten (height a ok i) (fun s => values (table a ok i s) b)
    (concatenate a ok values i b) (select a ok values i b)

theorem flat_eq (i : Fin n) (b : ℕ) :
    (List.ofFn (concatenate a ok values i b)).flatMap List.ofFn = flat a ok values i b := by
  have distribute {A B : Type} (f : A → List B) (xs : List (List A)) :
      xs.flatten.flatMap f = (xs.map (List.flatMap f)).flatten := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.flatten_cons,List.flatMap_append,List.map_cons,ih]
  rw [ordered,flat,distribute,List.map_ofFn]
  rfl

theorem size (i : Fin n) (b : ℕ) :
    (flat a ok values i b).length = (group a ok i).rows * 2 := by
  rw [← flat_eq]
  have len (m : ℕ) (v : Block m 1) :
      ((List.ofFn v).flatMap List.ofFn).length = m * 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.ofFn_succ,List.flatMap_cons,List.length_append,List.length_ofFn,ih,Nat.succ_mul,add_comm]
      rfl
  exact len _ _

/-- Fixed-width input to the column hash, with the length in field
elements. The byte order follows slot, physical row, then block lane. -/
theorem encoded (i : Fin n) (b : ℕ) :
    column a.ctx b (concatenate a ok values i b) =
      utf8 "LWH1" ++ List.ofFn a.ctx ++ littleEndian 8 b ++
        littleEndian 8 (flat a ok values i b).length ++ (flat a ok values i b).flatMap raw := by
  rw [column,size,← flat_eq,List.flatMap_assoc]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirTableBytes
