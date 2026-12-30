module
public import FormalProof4FHE.HasteBoots.HayateSwitchWeightBatch

@[expose] public section
/-! Split a weight slice into exact 2048-element inputs and the scalar remainder. Keep the original global block numbers. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Weight
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open InputIndexedOracle (Input Byte)
open TranscriptFrame (littleEndian)
open NativeTranscript (utf8)
open NativeRootMessage (payload)
open WhirMultiProof (Raw raw)


def groups (xs : Values) := Blocks.lanes 2047 (xs.length/2048) xs
def tail (xs : Values) := xs.drop (xs.length/2048*2048)

theorem groups_length (xs : Values) : (groups xs).length = xs.length/2048 :=
  Blocks.lanes_length _ _ _

theorem full (xs : Values) : ∀ ys ∈ groups xs, ys.length = 2048 := by
  intro ys h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  rw [List.length_take,List.length_drop]
  have lt := i.isLt
  omega

theorem head_messages (xs : Values) (g : ℕ) :
    Batch.messages g (xs.take 2048) =
      (Blocks.lanes 255 8 xs).mapIdx fun j b => blockKey (g*8+j) b := by
  apply List.ext_getElem
  · simp [Batch.messages,Blocks.lanes]
  intro i hi _
  have lt : i < 8 := by simpa [Batch.messages] using hi
  simp only [Batch.messages,Blocks.lanes,List.getElem_mapIdx,List.getElem_ofFn,Batch.keys,
    Batch.slice,List.drop_take,List.take_take,min_eq_left (show 256 ≤ 2048-i*256 by omega)]

def inputs : ℕ → List Values → List Log
  | _,[] => []
  | g,ys::ys' => Batch.messages g ys :: inputs (g+1) ys'

theorem inputs_length (g : ℕ) (ys : List Values) : (inputs g ys).length = ys.length := by
  induction ys generalizing g <;> simp_all [inputs]

theorem indexed_split (n g : ℕ) (xs : Values) (le : n*2048 ≤ xs.length) :
    (inputs g (Blocks.lanes 2047 n xs)).flatten ++
      Blocks.serial blockKey ((g+n)*8) 255 (xs.drop (n*2048)) =
        Blocks.serial blockKey (g*8) 255 xs := by
  induction n generalizing g xs with
  | zero => simp [Blocks.lanes,inputs]
  | succ n ih =>
    have bounds (a b : ℕ) (h : (n+1)*a ≤ b) : n*a ≤ b-a ∧ a ≤ b := by
      rw [Nat.succ_mul] at h
      omega
    obtain ⟨room,large⟩ := bounds _ _ le
    have rest : n*2048 ≤ (xs.drop 2048).length := by rw [List.length_drop]; exact room
    have pass := ih (g+1) (xs.drop 2048) rest
    rw [List.drop_drop,show 2048+n*2048 = (n+1)*2048 by rw [Nat.succ_mul,Nat.add_comm],
      show g+1+n = g+(n+1) by omega] at pass
    rw [Blocks.lanes_cons,inputs,List.flatten_cons,List.append_assoc,pass,head_messages]
    rw [Blocks.serial,Blocks.serial,Blocks.split 255 8 xs large,List.mapIdx_append,
      Blocks.lanes_length]
    rw [show 8*(255+1) = 2048 by decide, Nat.succ_mul g]
    simp only [add_assoc,add_comm 8]

theorem chunks_lift (xs : Values) : Blocks.chunks 255 (xs.map Serialize.lift) =
    (Blocks.chunks 255 xs).map (List.map Serialize.lift) := by
  induction xs using (measure (List.length (α := Sextic))).wf.induction with
  | h xs ih =>
    by_cases e : xs = []
    · subst xs
      have nil : Blocks.chunks 255 ([] : Values) = [] := by rw [Blocks.chunks,ite_eq_left rfl]
      rw [List.map_nil,nil,List.map_nil]
    have ne : xs.map Serialize.lift ≠ [] := by simpa
    have less : (xs.drop (255+1)).length < xs.length := by
      have := List.length_pos_iff.mpr e
      rw [List.length_drop]
      omega
    conv => rhs; rw [Blocks.chunks,ite_eq_right e]
    rw [Blocks.chunks,ite_eq_right ne,← List.map_take,← List.map_drop,ih _ less,List.map_cons]

theorem serial_lift (xs : Values) :
    Blocks.serial blockKey 0 255 xs = Wire.blocks (xs.map Serialize.lift) := by
  rw [Wire.blocks,Blocks.serial,Blocks.serial,chunks_lift]
  apply List.ext_getElem
  · simp
  intro i h k
  rw [List.getElem_mapIdx,List.getElem_mapIdx,List.getElem_map]
  rfl

theorem blocks_split (xs : Values) :
    (inputs 0 (groups xs)).flatten ++ Blocks.serial blockKey ((groups xs).length*8) 255
      (tail xs) = Wire.blocks (xs.map Serialize.lift) := by
  rw [groups_length,← serial_lift]
  simpa only [Nat.zero_add,Nat.zero_mul,groups,tail] using
    indexed_split (xs.length/2048) 0 xs (Nat.div_mul_le_self _ _)

end Weight

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
