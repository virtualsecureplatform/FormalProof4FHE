module
public import FormalProof4FHE.HasteBoots.HayateSwitchReaderView
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeReaderCount
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeReaderLeaf

@[expose] public section
/-! The decoder only asks for fixed widths. Read the Rust Option
and ControlFlow tags in the release layout, preserving a short input
as an ordinary None result. -/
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

def fixed (n : ℕ) : V → Option V
  | .custom (.bytes bs) => some (split n bs)
  | _ => none

def calls : ℕ → List V → Option V
  | 31,[.custom (.bytes bs)] => some (first bs)
  | 35,[v] => fixed 2 v
  | 36,[v] => fixed 4 v
  | 37,[v] => fixed 8 v
  | 48,[v] => fixed 64 v
  | 41,[.custom (.bytes bs)] => integer 2 bs
  | 42,[.custom (.bytes bs)] => integer 4 bs
  | 43,[.custom (.bytes bs)] => integer 8 bs
  | 32,[x] | 38,[x] | 39,[x] | 40,[x] | 47,[x] | 49,[x] => branch x
  | 33,[_] | 50,[_] | 83,[_] => some .absent
  | 34,[.word x] | 44,[.word x] => some (.word x)
  | 45,[.word x] => some (.pair (.word x) .empty)
  | 46,[.data 0 f] => some (.present (f 0))
  | 63,[.word x] => some (.word (Words.make x))
  | _,_ => none

def vm : VM := Code.plain calls

def readDigest (v : V) : Option Digest := do
  let .custom (.bytes bs) := v.field 0 | none
  if h : bs.length = 64 then
    some (fun i => bs[i.val]'(by rw [h]; exact i.isLt))
  else none

def digest : Run Digest := execute vm Code.readerDigest 5 readDigest
def word : Run GoldWord := execute vm Code.readerWord 6 readWord
def count : Run ℕ := execute vm Code.readerCount 17 number

theorem empty : count [] = some none := by rfl

def path (tag : Byte) (bs : Octets) (pc : ℕ) : Frame :=
  ⟨pc,[(2,.word tag.val),(3,blob bs)],()⟩

theorem count_branch (tag : Byte) (bs : Octets) :
    (path tag bs (if decide (tag.val < 251) then 8 else 9)).has
      (Code.invoke vm Code.readerCount 4 [blob (tag::bs)] ()) :=
  ⟨rfl,rfl,rfl,rfl,trivial⟩

theorem short (tag : Byte) (bs : Octets) (lt : tag.val < 251) :
    count (tag::bs) = some (some (tag.val,bs)) := by
  have h := count_branch tag bs
  rw [decide_eq_true lt,ite_eq_left rfl] at h
  obtain ⟨b,e⟩ := Entry.restart h
  rw [count,execute,Code.evaluate,Code.eval,show 17 = 4+13 from rfl,Code.invoke_add,e]
  rfl

end Reader
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
