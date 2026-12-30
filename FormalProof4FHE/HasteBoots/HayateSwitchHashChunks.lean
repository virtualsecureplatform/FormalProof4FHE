module
public import FormalProof4FHE.HasteBoots.HayateSwitchHashCallback
public import FormalProof4FHE.HasteBoots.HayateSwitchOpenOrder

@[expose] public section
/-! An eight-column chunk of positions and a chunk of eight times
the width in raw words describe the same columns. The statement also
covers the final short chunk. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open InputIndexedOracle (Byte Input)
open NativeRootMessage (Digest)
open WhirMultiProof (Raw raw)
open TranscriptFrame (littleEndian)
open Wire

namespace Hashing
variable {n d width : ℕ}


def batches (width : ℕ) (ids : List ℕ) (xs : List Raw) : List Chunk :=
  (Blocks.chunks 7 ids).zip (Blocks.chunks (8*width-1) xs)

def work (width : ℕ) (g : Chunk) : List ColumnData :=
  g.1.zip (Columns.pieces width g.2)

theorem split_symbols (f : ℕ → Column width) (ids : List ℕ) :
    (symbols f ids).take (8*width) = symbols f (ids.take 8) ∧
    (symbols f ids).drop (8*width) = symbols f (ids.drop 8) := by
  by_cases short : ids.length ≤ 8
  · have le : (symbols f ids).length ≤ 8*width := by
      rw [symbols_length,Nat.mul_comm 8]
      exact Nat.mul_le_mul_left _ short
    rw [List.take_of_length_le le,List.drop_eq_nil_of_le le,List.take_of_length_le short,
        List.drop_eq_nil_of_le short]
    exact ⟨rfl,rfl⟩
  · have split : symbols f ids = symbols f (ids.take 8) ++ symbols f (ids.drop 8) := by
      simp [symbols,← List.flatMap_append]
    have size : (symbols f (ids.take 8)).length = 8*width := by
      rw [symbols_length,List.length_take,min_eq_left (by omega),Nat.mul_comm]
    rw [split,← size,List.take_left,List.drop_left]
    exact ⟨rfl,rfl⟩

theorem chunk_symbols (pos : 0 < width) (f : ℕ → Column width) (ids : List ℕ) :
    Blocks.chunks (8*width-1) (symbols f ids) =
      (Blocks.chunks 7 ids).map (symbols f) := by
  by_cases nil : ids = []
  · subst ids
    simp [Blocks.chunks,symbols]
  have ne : symbols f ids ≠ [] := by
    apply List.length_pos_iff.mp
    rw [symbols_length]
    exact Nat.mul_pos pos (List.length_pos_iff.mpr nil)
  conv => rhs; rw [Blocks.chunks,ite_eq_right nil]
  rw [Blocks.chunks,ite_eq_right ne,
    show 8*width-1+1 = 8*width by omega,(split_symbols f ids).1,(split_symbols f ids).2,
    chunk_symbols pos f (ids.drop 8),List.map_cons]
termination_by ids.length
decreasing_by
  have := List.length_pos_iff.mpr nil
  rw [List.length_drop]
  omega

theorem zip_map {A B : Type} (f : A → B) (xs : List A) :
    xs.zip (xs.map f) = xs.map fun x => (x,f x) := by
  induction xs <;> simp_all

theorem batches_eq (pos : 0 < width) (f : ℕ → Column width) (ids : List ℕ) :
    batches width ids (symbols f ids) =
      (Blocks.chunks 7 ids).map fun is => (is,symbols f is) := by
  rw [batches,chunk_symbols pos,zip_map]

theorem work_eq (pos : 0 < width) (f : ℕ → Column width) {ids : List ℕ} (nd : ids.Nodup) :
    work width (ids,symbols f ids) = ids.map fun i => (i,List.ofFn (f i)) := by
  unfold work
  dsimp only
  rw [Columns.pieces_eq _ _ (symbols_length _ _) pos nd,zip_map]
  exact List.map_congr_left fun i hi => by rw [unpack_symbols f ids hi]

end Hashing

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
