module
public import FormalProof4FHE.HasteBoots.HayateSwitchWordsOps
public import FormalProof4FHE.HasteBoots.HayateGoldConvolution
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeRun
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeWide

@[expose] public section
/-! The extracted split-accumulator helpers. Overflowing addition
returns the low u128 and a carry. The two field operations use the
lazy u64 implementation for arbitrary representatives. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 750000
set_option exponentiation.threshold 1024

namespace Arithmetic
open NativeFields NativeFieldRepresentation NativeGoldArithmetic
open HayateGoldSix (K)
open HayateGoldSix.Lazy
open Wire (Sextic value sextic value_sextic)

abbrev V := Cell Unit

def trunc (x : ℕ) : GoldWord := ⟨x % 2^64, Nat.mod_lt _ (by decide)⟩

def services (op : Words.Ops) (id : ℕ) (xs : List V) : Option V :=
  match id,xs with
  | 478,[.wide x,.wide y] =>
    some (.pair (.wide ((x+y) % 2^128)) (.flag (decide (2^128 ≤ x+y))))
  | 479,[.flag b] => some (.word (if b then 1 else 0))
  | 480,[.wide x] => some (.word (op.wide ⟨x % 2^128,Nat.mod_lt _ (by decide)⟩).val)
  | 481,[.word x,.word y,.data 0 _] => some (.word (op.subReduce (trunc x) (trunc y)).val)
  | _,_ => none

def intrinsics := services Words.source

def words (x : Acc) : List V := [.wide x.1,.word x.2]

def unpack (c : V) : Option Acc :=
  match c.field 0,c.field 1 with
  | .wide x,.word y => some (x,y)
  | _,_ => none

def ops (id : ℕ) (xs : List V) : Option V :=
  match id with
  | 425 => Code.evaluate (Code.plain intrinsics) Code.goldAdd 3 xs
  | 426 => Code.evaluate (Code.plain intrinsics) Code.goldScale 1 xs
  | 427 => Code.evaluate (Code.plain intrinsics) Code.goldFinish 3 xs
  | 490 => Code.evaluate (Code.plain intrinsics) Code.goldMerge 3 xs
  | _ => none

theorem plus_run (x : Acc) (p : ℕ) :
    (ops 425 (words x ++ [.wide p])).bind unpack = some (plus x p) := by
  change some ((x.1+p) % 2^128,(x.2+if decide (2^128 ≤ x.1+p) then 1 else 0) % 2^64) = _
  simp only [decide_eq_true_eq,plus]

theorem scale_run (x : Acc) : (ops 426 (words x)).bind unpack = some (seven x) := by
  rfl

theorem merge_run (x y : Acc) :
    (ops 490 (words x ++ words y)).bind unpack = some (merge x y) := by
  change some ((x.1+y.1) % 2^128,
    ((x.2+y.2) % 2^64+if decide (2^128 ≤ x.1+y.1) then 1 else 0) % 2^64) = _
  simp only [decide_eq_true_eq,merge]

theorem finish_run (x : Acc) :
    ops 427 (words x) = some (.word (finish x).val) := by
  rw [ops,intrinsics,Words.source_eq]
  let a := reduce ⟨x.1 % 2^128,Nat.mod_lt _ (by decide)⟩
  change some (Cell.word (sub (trunc a.val) (trunc ((x.2 <<< 32) % 2^64))).val) = _
  have raw (w : GoldWord) : trunc w.val = w := Fin.ext (Nat.mod_eq_of_lt w.isLt)
  rw [raw a, show trunc ((x.2 <<< 32) % 2^64) = trunc (x.2 <<< 32) from raw (trunc (x.2 <<< 32))]
  rfl

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
