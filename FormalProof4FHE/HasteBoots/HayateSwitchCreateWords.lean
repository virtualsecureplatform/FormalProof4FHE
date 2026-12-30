module
public import FormalProof4FHE.HasteBoots.HayateSwitchSetupPack
public import FormalProof4FHE.HasteBoots.HayateSwitchDrawWord

@[expose] public section
/-! Stream prefixes and little-endian word chunks for the extracted setup generator. -/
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

namespace Creation
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open InputIndexedOracle (Input Byte)
open TranscriptFrame (littleEndian)
open WhirMultiProof (Raw raw baseValue array)
open NativeIndexInputView (readU64)
open HayateTape (Word)
open CanonicalByteMask (decode)
open Parameters (limb)
open Material (Data V bytes chunks file ok globals wordCall pieces)


abbrev Supply := ℕ → Word

def first (t : Supply) (n : ℕ) := (List.range n).map t
def later (t : Supply) (n : ℕ) : Supply := fun i => t (n+i)
def wordBytes (w : Word) : Bytes := List.ofFn w
def accepted (t : Supply) (n : ℕ) := Stream.keep (first t n)

theorem first_len (t : Supply) (n : ℕ) : (first t n).length = n := by simp [first]

theorem word_len (w : Word) : (wordBytes w).length = 8 := by
  rw [wordBytes,List.length_ofFn]
  rfl

theorem first_add (t : Supply) (n k : ℕ) :
    first t (n+k) = first t n ++ first (later t n) k := by
  rw [first,first,first,List.range_add,List.map_append,List.map_map]
  rfl

theorem accepted_add (t : Supply) (n k : ℕ) :
    accepted t (n+k) = accepted t n ++ accepted (later t n) k := by
  rw [accepted,first_add,Stream.keep,List.filterMap_append]
  rfl

theorem keep_le (ws : List Word) : (Stream.keep ws).length ≤ ws.length :=
  List.length_filterMap_le _ _

theorem accepted_le (t : Supply) (n : ℕ) : (accepted t n).length ≤ n :=
  (keep_le _).trans_eq (first_len _ _)

theorem lanes (ws : List Word) :
    Blocks.lanes 7 ws.length (ws.flatMap wordBytes) = ws.map wordBytes := by
  induction ws with
  | nil => simp [Blocks.lanes]
  | cons w ws ih =>
    rw [List.length_cons,Blocks.lanes_cons,List.flatMap_cons,List.map_cons]
    have len : 7+1 = (wordBytes w).length := (word_len w).symm
    rw [len,List.take_left,List.drop_left,ih]

theorem parts (ws : List Word) :
    pieces (ws.flatMap wordBytes) = ws.map wordBytes := by
  have len : (ws.flatMap wordBytes).length = ws.length * 8 := by
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      rw [List.flatMap_cons,List.length_append,word_len,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  rw [pieces,len,Nat.mul_div_cancel _ (by decide : 0 < 8),lanes]

theorem read_word (w : Word) : TranscriptFrame.fromLittleEndian (wordBytes w) = decode w :=
  CanonicalTranscriptSampler.fromLittleEndian_ofFn w

theorem emit (w : Word) (h : decode w < goldilocksModulus) :
    limb (decode w : Goldilocks) = wordBytes w := by
  rw [← read_word,Material.reencode _ (word_len w)]
  simp only [Material.bad,read_word,decide_eq_false_iff_not,not_le,h]

end Creation

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
