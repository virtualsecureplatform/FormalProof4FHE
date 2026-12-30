module
public import FormalProof4FHE.HasteBoots.HayateSwitchSparseWindow

@[expose] public section
/-! Byte ranges used by the three copy_from_slice calls. The two
array assignments and the copies assemble the exact 134-byte parent
message, with no unconstrained padding. -/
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


def readBytes (n : ℕ) (get : ℕ → V) : Input :=
  List.ofFn fun i : Fin n => Fin.ofNat 256 (num (get i))

def copy (get : ℕ → V) (start stop : ℕ) (src : Input) (i : ℕ) : V :=
  if start ≤ i ∧ i < stop then .word (src[i-start]?.getD 0).val else get i

theorem copy_append (a b : ℕ) (get : ℕ → V) (xs : Input) (size : a + xs.length = b) :
    readBytes b (copy get a b xs) = readBytes a get ++ xs := by
  have len : (readBytes a get).length = a := List.length_ofFn
  apply List.ext_getElem
  · simp [readBytes,size]
  intro i hi hj
  have ib : i < b := by simpa [readBytes] using hi
  by_cases lt : i < a
  · rw [List.getElem_append_left (by omega)]
    simp [readBytes,copy,not_le.mpr lt]
  · have rem : i - a < xs.length := by omega
    rw [List.getElem_append_right (by omega)]
    simp [readBytes,copy,le_of_not_gt lt,num,List.getElem?_eq_getElem rem]

def header (l : ℕ) (i : ℕ) : V :=
  if i = 1 then .word (l % 256) else if i = 0 then .word 1 else .word 0

def parentBytes (l i : ℕ) (x y : Digest) :=
  readBytes 134 (copy (copy (copy (header l) 2 6 (littleEndian 4 (i % 2^32)))
    6 70 (List.ofFn x)) 70 134 (List.ofFn y))

theorem parent_bytes (l i : ℕ) (x y : Digest) (fit : i < 2^32) :
    parentBytes l i x y = node l i (x,y) := by
  unfold parentBytes
  rw [copy_append _ _ _ _ (by simp),copy_append _ _ _ _ (by simp),
    copy_append _ _ _ _ (by simp [TranscriptFrame.littleEndian_length]),
    Nat.mod_eq_of_lt fit]
  have two : readBytes 2 (header l) = [1,⟨l % 256,by omega⟩] := by
    simp [readBytes,List.ofFn_succ,header,num,Fin.ofNat]
  simp only [two,node,NativeRootMessage.payload,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.append_assoc]

end Merkle

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
