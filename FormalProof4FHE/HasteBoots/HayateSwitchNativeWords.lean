module
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeNativeNormal
public import FormalProof4FHE.HasteBoots.HayateSwitchWordsOps
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePath
public import FormalProof4FHE.HasteBoots.NativeGoldNtt

@[expose] public section
/-! The native FFT crosses the transparent field wrapper in both
directions. Keep every lazy word until the monomorphized Rust
canonicalized call and use the exact stored value for each slice. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Native
open NativeFields NativeFieldRepresentation
open NativeGoldSolinas (Word canonical raw)
open Source.Code (Entry Path Total)

abbrev Data := Word
abbrev V := Cell Data
abbrev VM := Machine Data Unit
abbrev Seq := ℕ → GoldWord
abbrev Frame := Entry Data Unit

def field (x : GoldWord) : V := .pair (.word x.val) .empty

def unpack (v : V) : Option GoldWord :=
  match v.field 0 with
  | .word n => some (Words.word n)
  | _ => none

theorem unpack_eq (x : GoldWord) : unpack (field x) = some x :=
  congrArg some (Words.word_val x)

def viaCanon (f : GoldWord → Option Words.V) : VM :=
  Code.plain fun id xs =>
    match id,xs with
    | 291,[.word n] =>
      match f (Words.word n) with
      | some (.word x) => some (.word x)
      | _ => none
    | _,_ => none

def cast (v : V) :=
  ((Code.evaluate (viaCanon (Words.canon false)) Code.canonicalWord 2 [v]).bind unpack).map field

theorem cast_eq (x : GoldWord) : cast (field x) = some (field (raw (canonical x))) := by
  rw [cast,show Words.canon false = _ from funext (Words.canon_eq false)]
  change some (field (Words.word (goldCanonical (Words.word x.val)))) = _
  rw [Words.word_val]
  exact congrArg (some ∘ field) (Words.word_val (raw (canonical x)))

def cells (x : Seq) := fun i => field (x i)
def array (n : ℕ) (x : Seq) : V := .vector n (cells x)

def read (f : ℕ → V) : Seq := fun i => (unpack (f i)).getD 0

theorem read_cells (x : Seq) : read (cells x) = x := by
  funext i
  rw [read,cells,unpack_eq]
  rfl

def partialRow (x : Seq) (i : ℕ) : Seq :=
  fun j => if j < i then raw (canonical (x j)) else x j

theorem initial (x : Seq) : partialRow x 0 = x :=
  funext fun j => ite_eq_right (Nat.not_lt_zero j)

theorem current (x : Seq) (i : ℕ) : partialRow x i i = x i :=
  ite_eq_right (lt_irrefl i)

theorem update (x : Seq) {n i : ℕ} (lt : i < n) :
    (array n (partialRow x i)).replace [i] (field (raw (canonical (x i)))) =
      array n (partialRow x (i+1)) := by
  simp only [array,Cell.replace,ite_eq_left lt]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp [cells,partialRow]
  · have eq : j < i+1 ↔ j < i := by omega
    simp [cells,partialRow,h,eq]

def chunkVM : VM := Code.plain fun id xs =>
  match id,xs with
  | 272,[.vector n _] => some (.word n)
  | 536,[v] => cast v
  | _,_ => none

abbrev body := Code.canonicalChunk

def chunk (n : ℕ) (v : V) :=
  Code.mutate chunkVM body (1+(6*n+2)) [Code.borrow body] v ()

end Native
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
