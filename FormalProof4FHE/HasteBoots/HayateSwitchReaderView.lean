module
public import FormalProof4FHE.HasteBoots.HayateSwitchBincode
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePath
public import FormalProof4FHE.HasteBoots.HayateSwitchWordsOps

@[expose] public section
/-! Mutable locals are confined to a single reader. Each Rust
return carries a typed value and the exact borrowed suffix. Keep
a returned None distinct from a failed execution or conversion. -/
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

inductive Data
  | bytes (xs : Octets)
  | scalar (x : Sextic)

abbrev V := Cell Data
abbrev M := Locals Data Unit
abbrev VM := Machine Data Unit
abbrev Frame := Entry Data Unit
abbrev ReplyOf (X : Type) := Option (X × Octets)
abbrev Run (X : Type) := Octets → Option (ReplyOf X)
abbrev Read (X : Type) := V → Option X
abbrev Put (X : Type) := X → V

def blob (bs : Octets) : V := .custom (.bytes bs)
def scalar (x : Sextic) : V := .custom (.scalar x)
def limb (x : GoldWord) : V := .word x.val

def packed (put : Put X) : ReplyOf X → V
  | some (x,rest) => .present (.pair (put x) (blob rest))
  | none => .absent

def unpack (get : Read X) : V → Option (ReplyOf X)
  | .data 0 _ => some none
  | .data 1 f => do
    let x ← get ((f 0).field 0)
    let .custom (.bytes rest) := (f 0).field 1 | none
    pure (some (x,rest))
  | _ => none

def execute (vm : VM) (p : Body) (n : ℕ) (get : Read X) (bs : Octets) :=
  (Code.evaluate vm p n [blob bs]).bind (unpack get)

def branch : V → Option V
  | .data 0 _ => some (.present .absent)
  | .data 1 f => some (.pair (f 0) .empty)
  | _ => none

def split (n : ℕ) (bs : Octets) : V :=
  if n ≤ bs.length then .present (.pair (blob (bs.take n)) (blob (bs.drop n))) else .absent

def first : Octets → V
  | [] => .absent
  | b::bs => .present (.pair (.word b.val) (blob bs))

def integer (n : ℕ) (bs : Octets) : Option V :=
  if bs.length = n then some (.word (fromLittleEndian bs)) else none

def number : Read ℕ
  | .word n => some n
  | _ => none

def readWord : Read GoldWord
  | .word n => some (Words.word n)
  | _ => none

def readScalar : Read Sextic
  | .custom (.scalar x) => some x
  | _ => none

theorem read_limb (x : GoldWord) : readWord (limb x) = some x :=
  congrArg some (Words.word_val _)

theorem read_scalar (x : Sextic) : readScalar (scalar x) = some x := rfl

theorem packed_eq {put : Put X} {get : Read X} (h : ∀ x, get (put x) = some x)
    (r : ReplyOf X) : unpack get (packed put r) = some r := by
  rcases r with _|⟨x,t⟩
  · rfl
  · change (get (put x)).bind (fun y => some (some (y,t))) = _
    rw [h]
    rfl

end Reader
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
