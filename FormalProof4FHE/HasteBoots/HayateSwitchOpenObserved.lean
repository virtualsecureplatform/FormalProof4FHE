module
public import FormalProof4FHE.HasteBoots.HayateSwitchOpenValues

@[expose] public section
/-! The word count for sparse columns fits usize in both formats.
The value iterator visits exactly the requested columns in increasing
order. Malformed buffers return the Rust None variant. -/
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

namespace Linked
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Model


theorem fmt_width (a : Setup) (j : Fin 6) (base : Bool) :
    (Model.format a j base).width = 2^(P a j).d * (if base then 1 else 6) := by
  cases base <;> simp [Model.format,prime,sexticFmt]

theorem format_size (a : Setup) (j : Fin 6) (base : Bool) :
    let w := (Model.format a j base).width
    0 < w ∧ w < 2^64 ∧ w * (P a j).count < 2^64 := by
  have limits : ∀ i : Fin 6, ∀ b : Bool, let w := 2^(depth i) * (if b then 1 else 6)
      0 < w ∧ w < 2^64 ∧ w * (stage i).draws < 2^64 := by decide +kernel
  rw [fmt_width]
  exact limits j base

theorem symbol_size (base : Bool) (ids : (P a j).Draws) :
    (Model.format a j base).width * (Wire.positions ids).length < 2^64 := by
  have few : (Wire.positions ids).length ≤ (P a j).count := by
    rw [position_order,List.length_map,Finset.length_sort]
    exact picks_card ids
  exact (Nat.mul_le_mul_left _ few).trans_lt (format_size a j base).2.2

theorem one_value (base : Bool) (op : Sparse) (ids : (P a j).Draws)
    (γ : Fin (P a j).d → K) (i : (P a j).Col) :
    let fmt := Model.format a j base
    Columns.one base (Columns.weights γ) (List.ofFn
      (unpack fmt.width (Wire.positions ids) op.symbols i.val)) =
      some (fmt.observe op ids γ i) := by
  cases base
  · exact Columns.one_ext γ _
  · exact Columns.one_base γ _

theorem value_list (base : Bool) (op : Sparse) (ids : (P a j).Draws)
    (γ : Fin (P a j).d → K) (is : List (P a j).Col) :
    let fmt := Model.format a j base
    (is.map fun i => List.ofFn (unpack fmt.width (Wire.positions ids) op.symbols i.val)).mapM
      (Columns.one base (Columns.weights γ)) = some (is.map (fmt.observe op ids γ)) := by
  dsimp only
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons,List.mapM_cons,one_value base op ids γ i]
    simp only [Option.bind_eq_bind,Option.bind_some,ih,List.map_cons]
    rfl

theorem value_chunks (base : Bool) (op : Sparse) (ids : (P a j).Draws)
    (γ : Fin (P a j).d → K)
    (size : op.symbols.length = (Model.format a j base).width * (Wire.positions ids).length) :
    let fmt := Model.format a j base
    (Columns.pieces fmt.width op.symbols).mapM (Columns.one base (Columns.weights γ)) =
      some (requested (p := P a j) ids (fmt.observe op ids γ)) := by
  dsimp only
  rw [Columns.pieces_eq _ _ size (format_size a j base).1 (List.nodup_dedup _)]
  conv => lhs; arg 2; arg 2; rw [position_order]
  rw [List.map_map]
  exact value_list base op ids γ _

def result : Option (List K) → Slot a
  | some xs => .present (vector xs).cell
  | none => .absent

def observed (j : Fin 6) (op : Sparse) (ids : (P a j).Draws)
    (γ : Fin d → K) (base : Bool) : Option (Slot a) :=
  let rows := Rust.takeN (P a j).d 0 (List.ofFn γ)
  (Columns.values op.symbols (Wire.positions ids) (Columns.weights rows) base).map result

theorem observed_eq (j : Fin 6) (op : Sparse) (ids : (P a j).Draws)
    (γ : Fin d → K) (base : Bool) :
    observed j op ids γ base = some (Model.observed a j op ids γ base) := by
  let rows := Rust.takeN (P a j).d 0 (List.ofFn γ)
  have width : Columns.widthOf (Columns.weights rows) base = (Model.format a j base).width := by
    rw [Columns.widthOf,Columns.weights,List.length_ofFn,← fmt_width,
      Nat.mod_eq_of_lt (format_size a j base).2.1]
  unfold observed Model.observed
  dsimp only
  rw [Columns.values_eq,width,Nat.mod_eq_of_lt (symbol_size base ids)]
  split
  · rename_i size
    rw [value_chunks base op ids rows size]
    rfl
  · rfl

end Linked

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
