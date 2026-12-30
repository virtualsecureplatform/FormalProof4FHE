module
public import FormalProof4FHE.HasteBoots.HayateSwitchOrbitView

@[expose] public section
/-! The primitive transform is specified in bit-reversed order. The call to
reverse_bits, wrapping shift and subsequent checked index execute in the
extracted closure. The two permutations cancel at every valid column. -/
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

namespace Orbit
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Model
variable {p : Plan K}
variable {enc : Encoder p}
open ConcreteNTTBitReverse

def permutation (m : Fin d → Goldilocks) (n : ℕ) (g : Goldilocks) (i : Fin n) :=
  row Fin.val (g ^ word n.log2 i.val) m

def orbit (m : Fin d → Goldilocks) (g : Goldilocks) (i : Fin n) :=
  row Fin.val (g ^ i.val) m

def lookup : ℕ → List V → Option V
  | 452,[.word i] => some (.word (BitVec.ofNat 64 i).reverse.toNat)
  | 368,[v,.word i] => get v i
  | _,_ => none

def atValue (v : V) (i : ℕ) :=
  Code.evaluate (Code.plain lookup) Code.valueAt 2 [.pair v .empty,.pair (.word i) .empty]

theorem atValue_eq (f : Fin n → Goldilocks) (i : Fin n) :
    atValue (vec f) i = some (.custom (f i)) := by
  let vm := Code.plain lookup
  let xs : List V := [.pair (vec f) .empty,.pair (.word i) .empty]
  let m := Code.before vm Code.valueAt 0 xs ()
  have step : Code.invoke vm Code.valueAt 1 xs () =
      Code.resume 4 2 ((get (vec f) i).map (·,m)) := rfl
  unfold atValue Code.evaluate Code.eval
  rw [Code.invoke_add _ _ 1 1,step,get_eq]
  rfl

def shift (n : ℕ) := (64+2^64-n.log2) % 2^64

def reorder (v : V) (s i : ℕ) :=
  Code.evaluate (Code.plain lookup) Code.reverseAt 3 [.pair v (.word s),.pair (.word i) .empty]

theorem undo (ok : Fits enc) (m : Fin d → Goldilocks) (i : p.Col) :
    get (vec (permutation m p.n enc.g))
        ((BitVec.ofNat 64 i.val).reverse.toNat >>> (shift p.n % 64)) =
      some (.custom (orbit m enc.g i)) := by
  have ⟨lo,hi⟩ := ok.bits
  have s : shift p.n % 64 = 64 - p.n.log2 := by
    rw [shift,show 64+2^64-p.n.log2 = 64-p.n.log2+2^64 by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  have lt := (word_lt p.n.log2 i.val hi.le).trans_eq ok.pow.symm
  let j : p.Col := ⟨word p.n.log2 i.val,lt⟩
  rw [s,← BitVec.toNat_ushiftRight]
  change get (vec (permutation m p.n enc.g)) j.val = _
  rw [get_eq _ j]
  change some (Cell.custom (row Fin.val
    (enc.g ^ word p.n.log2 (word p.n.log2 i.val)) m)) = _
  rw [word_involutive _ _ hi.le (i.isLt.trans_eq ok.pow)]
  rfl

theorem reorder_eq (ok : Fits enc) (m : Fin d → Goldilocks) (i : p.Col) :
    reorder (vec (permutation m p.n enc.g)) (shift p.n) i =
      some (.custom (orbit m enc.g i)) := by
  let vm := Code.plain lookup
  let v := vec (permutation m p.n enc.g)
  let xs : List V := [.pair v (.word (shift p.n)),.pair (.word i) .empty]
  let b := Code.before vm Code.reverseAt 1 xs ()
  have step : Code.invoke vm Code.reverseAt 2 xs () =
      Code.resume 4 4 ((get v ((BitVec.ofNat 64 i.val).reverse.toNat >>> (shift p.n % 64))).map
        (·,b)) := rfl
  unfold reorder Code.evaluate Code.eval
  rw [Code.invoke_add _ _ 2 1,step,undo ok m i]
  rfl

end Orbit

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
