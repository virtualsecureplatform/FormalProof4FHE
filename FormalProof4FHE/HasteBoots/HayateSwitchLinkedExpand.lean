module
public import FormalProof4FHE.HasteBoots.HayateSwitchExpandOuter
public import FormalProof4FHE.HasteBoots.HayateSwitchLinkedOpen

@[expose] public section
/-! The model represents an equality table by its generating point.
Attach that label only with a proof of the exact vector returned by
the extracted helper. The proof is erased from the return adapter. -/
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


open Expansion (V vals arr execute extend coeff)

def table (γ : Fin d → K) : V :=
  arr (2^d) fun i => eqWeight γ (fun l => i.testBit l.val)

theorem table_return (γ : Fin d → K) (lt : d < 64) :
    execute d (extend γ) = some (table γ) := by
  rw [Expansion.execute_eq _ lt]
  have eq : coeff (extend γ) d =
      fun i : ℕ => eqWeight γ (fun l => i.testBit l.val) :=
    funext fun i => Expansion.final_coeff γ (⟨i,Nat.lt_succ_self i⟩ : Fin (i+1))
  rw [eq]
  rfl

def label (γ : Fin d → K) (h : Cursor) (out : Option V)
    (_ : out = some (table γ)) : Read a :=
  out.map fun _ => (.custom (.rows d γ),h)

def readRows (x : Slot a) (h : Cursor) : Read a :=
  let xs := elements x
  if lt : xs.length < 64 then
    let γ := Rust.takeN xs.length 0 xs
    label γ h (execute xs.length (extend γ)) (table_return γ lt)
  else none

theorem readRows_eq (x : Slot a) (h : Cursor) :
    readRows x h = Model.expand x h := by
  unfold readRows Model.expand
  dsimp only
  split
  · rename_i lt
    rw [label,table_return _ lt]
    rfl
  · rfl

def expandRead (api : Backend) (top : Fin 6) (id : ℕ) (xs : List (Slot a))
    (h : Cursor) : Read a :=
  match id,xs with
  | 24,[x] => readRows x h
  | _,_ => openRead api top id xs h

theorem expandRead_eq (api : Backend) (top : Fin 6) :
    expandRead (a := a) api top = Model.read api top := by
  funext id xs h
  unfold expandRead
  rw [openRead_eq]
  split
  · exact readRows_eq _ _
  · rfl

end Linked

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
