module
public import FormalProof4FHE.HasteBoots.HayateSwitchGoldWire
public import FormalProof4FHE.HasteBoots.HayateSwitchNativeChunk

@[expose] public section
/-! The integer plan receives a canonical slice, including for lazy
inputs. At a call boundary keeping only the field residue, the same
in-place normalization preserves the value at every index. -/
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

def toList (n : ℕ) (x : Seq) : List GoldWord :=
  List.ofFn (fun i : Fin n => x i)

def words (v : V) : Option (List GoldWord) :=
  match v with
  | .vector n f => some (toList n (read f))
  | _ => none

theorem words_array (n : ℕ) (x : Seq) : words (array n x) = some (toList n x) := by
  change some (toList n (read (cells x))) = _
  rw [read_cells]

theorem prefix_eq (n : ℕ) (x : Seq) :
    toList n (partialRow x n) = (toList n x).map (raw ∘ canonical) := by
  rw [toList,toList,List.map_ofFn]
  congr 1
  funext i
  exact ite_eq_left i.isLt

def asWord (x : GoldWord) : Option Word :=
  if h : x.val < goldilocksModulus then some ⟨x.val,h⟩ else none

theorem asWord_raw (y : Word) : asWord (raw y) = some y := by
  rw [asWord,dite_eq_left (show (raw y).val < goldilocksModulus from y.isLt)]
  rfl

theorem valid (xs : List GoldWord) :
    (xs.map (raw ∘ canonical)).mapM asWord = some (xs.map canonical) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.mapM_cons,Function.comp_apply,asWord_raw,ih]
    rfl

def normalized (v : V) : Option V := do
  let .vector n _ := v | none
  let (_,out,_) ← chunk n v
  pure out

theorem normalized_eq (n : ℕ) (x : Seq) (fit : n < 2^64) :
    normalized (array n x) = some (array n (partialRow x n)) := by
  change (do
    let (_,out,_) ← chunk n (array n x)
    pure out) = _
  rw [chunk_eq n x fit]
  rfl

theorem preserved (n : ℕ) (x : Seq) (j : ℕ) :
    goldValue (partialRow x n j) = goldValue (x j) := by
  rw [partialRow]
  split
  · exact NativeGoldSolinas.canonical_value (x j)
  · rfl

abbrev Row := ℕ → Goldilocks

def represent (x : Row) : Seq := fun i => Wire.gold (x i)

def mapField : V → Option Row
  | .vector _ f => some (goldValue ∘ read f)
  | _ => none

def canonicalize (n : ℕ) (x : Row) :=
  (normalized (array (n % 2^64) (represent x))).bind mapField

theorem canonicalize_eq (n : ℕ) (x : Row) : canonicalize n x = some x := by
  rw [canonicalize,normalized_eq _ _ (Nat.mod_lt _ (by decide)),Option.bind_some]
  change some (goldValue ∘ read (cells _)) = _
  rw [read_cells]
  congr 1
  funext i
  rw [Function.comp_apply,preserved]
  exact Wire.gold_eq (x i)

end Native
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
