module
public import FormalProof4FHE.HasteBoots.HayateSwitchReaderArrays
public import FormalProof4FHE.HasteBoots.HayateSwitchCoeffCast

@[expose] public section
/-! Track the initialized prefix of the fixed-size Rust array.
Run the checked from_base_slice implementation before projecting any
field value, preserving even the noncanonical limbs. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Reader
open InputIndexedOracle (Byte)
open InputIndexedOracle renaming Input → Octets
open NativeUsizeMessage (Usize)
open NativeRootMessage (Digest)
open NativeFieldRepresentation (GoldWord)
open TranscriptFrame (fromLittleEndian)
open Wire (Sextic)
open Wire.Replay
open Source.Code (Entry Path Total)

def contents (xs : List GoldWord) : ℕ → V := fun i => limb (xs[i]?.getD 0)
def buf (xs : List GoldWord) : V := .vector 6 (contents xs)

theorem blank : Cell.vector 6 (fun _ => .word 0) = buf [] := by
  rfl

theorem write (xs : List GoldWord) (x : GoldWord) (lt : xs.length < 6) :
    (buf xs).replace [xs.length] (limb x) = buf (xs ++ [x]) := by
  simp only [buf,Cell.replace,ite_eq_left lt]
  congr 1
  funext i
  by_cases h : i = xs.length
  · subst i
    simp [contents]
  · rw [ite_eq_right h,contents,contents]
    by_cases hi : i < xs.length
    · rw [List.getElem?_append_left hi]
    · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp; omega)]

theorem collect_buf (xs : List GoldWord) (len : xs.length = 6) :
    collect readWord 6 (contents xs) = some xs := by
  rw [← len]
  apply collect_eq read_limb
  intro i
  rw [contents,List.getElem?_eq_getElem i.isLt]
  rfl

open Arithmetic.Coeff (raw)

def fromSlice (xs : List GoldWord) :=
  (Code.evaluate (Code.plain Arithmetic.Coeff.copy) Code.fieldRead 2
    [Arithmetic.Coeff.words xs]).map (fun v => Arithmetic.unpackRow (v.field 0))

theorem fromSlice_eq (xs : List GoldWord) (len : xs.length = 6) :
    fromSlice xs = some (raw xs) := by
  let f := fun i : ℕ => Arithmetic.gold (xs[i]?.getD 0).val
  rw [fromSlice,Arithmetic.Coeff.words,len]
  change some (Arithmetic.unpackRow (.vector 6 f)) = _
  congr 1
  apply Arithmetic.unpack_eq
  intro d
  fin_cases d <;> rfl

def finish : V → Option V
  | .vector n f => ((collect readWord n f).bind fromSlice).map scalar
  | _ => none

theorem finish_eq (xs : List GoldWord) (len : xs.length = 6) :
    finish (buf xs) = some (scalar (raw xs)) := by
  rw [buf,finish,collect_buf xs len,Option.bind_some,fromSlice_eq xs len]
  rfl

end Reader
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
