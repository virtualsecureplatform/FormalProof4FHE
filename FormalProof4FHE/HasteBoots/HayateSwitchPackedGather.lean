module
public import FormalProof4FHE.HasteBoots.HayateSwitchPackedOps
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeVectorData
public import FormalProof4FHE.HasteBoots.HayateSwitchWire

@[expose] public section
/-! The six gathers operate on a byte-addressed window of exactly
eight consecutive sextics. The constant scale is checked in extraction.
Reject an unaligned or out-of-window access before reading any lane. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Packed
open NativeFields NativeFieldRepresentation
open HayateGoldSix HayateGoldSix.Simd

open Wire (Sextic)

abbrev Columns := Fin 6 → Reg

def array {n : ℕ} (f : Fin n → Reg) : V :=
  .vector n fun i => if h : i < n then .custom (f ⟨i,h⟩) else .empty

def columns (a : ℕ → Sextic) (start : ℕ) : Columns :=
  fun d i => a (start + i.val) d

def window (a : ℕ → Sextic) (start j : ℕ) : U :=
  a (start + j/6) ⟨j%6,Nat.mod_lt j (by decide)⟩

def loads (mem : ℕ → U) (id : ℕ) (xs : List V) : Option V :=
  match id,xs with
  | 509,[.word h,.word g,.word f,.word e,.word d,.word c,.word b,.word a] =>
    some (.custom (fun i => word (![a,b,c,d,e,f,g,h] i)))
  | 511,[.word p,.word j] =>
    if p+8*j ≤ 384 then some (.word (p+8*j)) else none
  | 510,[.custom k,.word p] =>
    if p%8 = 0 ∧ ∀ i, p+8*(k i).val+8 ≤ 384 then
      some (.custom fun i => mem ((p+8*(k i).val)/8))
    else none
  | _,_ => none

def gather (a : ℕ → Sextic) (start : ℕ) :=
  Code.evaluate (Code.plain (loads (window a start))) Code.avxGather 13 [.word 0]

theorem gather_run (a : ℕ → Sextic) (start : ℕ) (d : Fin 6) :
    (gather a start).map (·.part d.val) = some (.custom (columns a start d)) := by
  fin_cases d <;>
    (change some (Cell.custom (_ : Reg)) = some (Cell.custom _)
     apply congrArg (some ∘ Cell.custom)
     funext i
     fin_cases i <;> rfl)

theorem gather_slice (a : ℕ → Sextic) (start n : ℕ) (h : start+8 ≤ n)
    (d : Fin 6) (i : Lane) :
    start+i.val < n ∧ (gather a start).map (·.part d.val) =
      some (.custom fun j => a (start+j.val) d) := by
  exact ⟨by omega,gather_run a start d⟩

def reg : V → Reg
  | .custom r => r
  | _ => dup (word 0)

def unpack (c : V) : Columns := fun d => reg (c.part d.val)

theorem columns_run (a : ℕ → Sextic) (start : ℕ) :
    (gather a start).map unpack = some (columns a start) := by
  have h := gather_run a start
  cases e : gather a start with
  | none => specialize h 0; simp [e] at h
  | some v =>
    refine congrArg some ?_
    funext d
    specialize h d
    simp only [e,Option.map_some,Option.some.injEq] at h
    rw [unpack,h]
    rfl

end Packed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
