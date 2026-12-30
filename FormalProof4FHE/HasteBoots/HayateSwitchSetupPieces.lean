module
public import FormalProof4FHE.HasteBoots.HayateSwitchSetupGeometry

@[expose] public section
/-! Canonicality of exact eight-byte chunks characterizes the full setup file. -/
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

namespace Material
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open InputIndexedOracle (Input Byte)
open TranscriptFrame (littleEndian)
open WhirMultiProof (Raw raw baseValue array)
open NativeIndexInputView (readU64)
open TranscriptFrame (fromLittleEndian)
open Parameters (limb limb_len)

def pieces (x : Bytes) := Blocks.lanes 7 (x.length/8) x
def bad (x : Bytes) := decide (fromLittleEndian x ≥ goldilocksModulus)
def valid (x : Bytes) (n : ℕ) := x.length = n*8 ∧ (pieces x).any bad = false

theorem piece_size (x : Bytes) : ∀ y ∈ pieces x, y.length = 8 := by
  intro y h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  rw [List.length_take,List.length_drop]
  have lt := i.isLt
  omega

theorem exact_bytes (x : Bytes) (h : x.length = n*8) : (pieces x).flatten = x := by
  have eq : pieces x = Blocks.chunks 7 x := by
    rw [pieces,h,Nat.mul_div_cancel _ (by decide : 0 < 8),Blocks.split 7 n x h.ge,
      List.drop_eq_nil_of_le h.le,Blocks.chunks,ite_eq_left rfl,List.append_nil]
  rw [eq,Blocks.flatten]

theorem decode_limb (u : Goldilocks) : fromLittleEndian (limb u) = (gold u).val :=
  TranscriptFrame.fromLittleEndian_littleEndian 8 _ (gold u).isLt

theorem good_limb (u : Goldilocks) : bad (limb u) = false := by
  rw [bad,decode_limb]
  exact decide_eq_false (show ¬ (gold u).val ≥ goldilocksModulus from Nat.not_le.mpr (ZMod.val_lt u))

theorem reencode (y : Bytes) (len : y.length = 8) (ok : bad y = false) :
    limb (fromLittleEndian y : Goldilocks) = y := by
  have room : fromLittleEndian y < goldilocksModulus := by
    simpa [bad] using ok
  have h : fromLittleEndian y < 2^64 := by
    have lt := TranscriptFrame.fromLittleEndian_lt y
    rw [len] at lt
    exact lt
  let w : Raw := ⟨fromLittleEndian y,h⟩
  change raw (gold (baseValue w)) = y
  rw [Parameters.canonical w room,raw]
  change littleEndian 8 (fromLittleEndian y) = y
  rw [← len,TranscriptFrame.littleEndian_fromLittleEndian]

theorem lanes_limbs (xs : List Goldilocks) :
    Blocks.lanes 7 xs.length (xs.flatMap limb) = xs.map limb := by
  induction xs with
  | nil => simp [Blocks.lanes]
  | cons x xs ih =>
    rw [List.length_cons,Blocks.lanes_cons,List.flatMap_cons,List.map_cons]
    have len : 7+1 = (limb x).length := (limb_len x).symm
    rw [len,List.take_left,List.drop_left,ih]

theorem pieces_array (v : Fin n → Goldilocks) :
    pieces (array limb v) = (List.ofFn v).map limb := by
  rw [pieces,WhirMultiProof.array_len _ limb_len,Nat.mul_div_cancel _ (by decide : 0 < 8)]
  simpa only [List.length_ofFn,array] using lanes_limbs (List.ofFn v)

theorem valid_iff (x : Bytes) : valid x n ↔ ∃ v : Fin n → Goldilocks, x = array limb v := by
  constructor
  · rintro ⟨len,ok⟩
    let f (i : Fin n) := (x.drop (i.val*8)).take 8
    have eq : pieces x = List.ofFn f := by
      rw [pieces,len,Nat.mul_div_cancel _ (by decide : 0 < 8)]
      rfl
    refine ⟨fun i => (fromLittleEndian (f i) : Goldilocks),?_⟩
    have back : pieces x =
        (List.ofFn (fun i => (fromLittleEndian (f i) : Goldilocks))).map limb := by
      rw [eq,List.map_ofFn]
      congr 1
      funext i
      have mem : f i ∈ pieces x := eq ▸ List.mem_ofFn.mpr ⟨i,rfl⟩
      exact (reencode (f i) (piece_size x _ mem) (by simpa using List.any_eq_false.mp ok _ mem)).symm
    rw [← exact_bytes x len,back,array,List.flatMap_def]
  rintro ⟨v,rfl⟩
  refine ⟨WhirMultiProof.array_len _ limb_len v,?_⟩
  rw [pieces_array,List.any_eq_false]
  intro y mem
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp mem
  simp [good_limb]

theorem file_iff (x : Bytes) :
    valid x Parameters.total ↔ ∃ a : Setup, x = Parameters.file a := by
  rw [valid_iff]
  constructor
  · rintro ⟨v,h⟩
    refine ⟨Parameters.assemble v,?_⟩
    rw [Parameters.file,Equiv.symm_apply_apply]
    exact h
  rintro ⟨a,h⟩
  exact ⟨Parameters.assemble.symm a,h⟩

end Material

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
