module
public import FormalProof4FHE.HasteBoots.HayateSwitchBaseInvariant

@[expose] public section
/-! The Rust accumulator is an array of six pairs of carry chains.
Use a single checked index for each load and replacement. The repeat
initializer supplies the default value outside the visible array. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Arithmetic
open NativeFields NativeFieldRepresentation NativeGoldArithmetic
open HayateGoldSix (K)
open HayateGoldSix.Lazy
open Wire (Sextic value sextic value_sextic)

namespace BaseDot
open Source.Code (Entry Path Total)

abbrev State := Fin 6 → Chains
def zeros : State := fun _ => ((0,0),(0,0))

def stack (s : State) : V :=
  .vector 6 fun j => if h : j < 6 then pack (s ⟨j,h⟩) else pack ((0,0),(0,0))

def get (s : State) (j : ℕ) :=
  if j < 6 then (if h : j < 6 then pack (s ⟨j,h⟩) else pack ((0,0),(0,0)))
  else (Cell.empty : V)

theorem take (s : State) (d : Fin 6) : get s d.val = pack (s d) := by
  simp [get,d.isLt]

theorem store (s : State) (d : Fin 6) (a : Chains) :
    (stack s).replace [d.val] (pack a) = stack (Function.update s d a) := by
  simp only [stack,Cell.replace,ite_eq_left d.isLt]
  congr 1
  funext j
  by_cases e : j = d.val
  · subst j
    simp [d.isLt]
  · rw [ite_eq_right e]
    split
    · rename_i h
      rw [Function.update_of_ne (show (⟨j,h⟩ : Fin 6) ≠ d from fun h => e (congrArg Fin.val h))]
    · rfl

abbrev rowBody := Code.baseRows
def rowCall (id : ℕ) (xs : List V) : Option V := if id = 563 then step xs else none
abbrev rowVM := Code.plain rowCall
def fuel (n : ℕ) := 36*n+2
def rows (w x : V) (n : ℕ) := Code.evaluate rowVM rowBody (1+fuel n) [w,x,.word n]

namespace Task
variable (t : Task) (i : ℕ) (s : State)

def rowArgs := [t.weights,t.scalars,.word t.len]

def outer : Entry Unit Unit :=
  ⟨1,[(1,t.weights),(2,t.scalars),(3,.word t.len),(4,stack s),(8,.word i)],()⟩

def inner (d : ℕ) : Entry Unit Unit :=
  ⟨4,(12,.flag (t.wide i))::(16,.word d)::(t.outer i s).live,()⟩

theorem enter_rows :
    (t.outer 0 zeros).has (Code.invoke rowVM rowBody 1 t.rowArgs ()) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,rfl,trivial⟩
  change Cell.vector 6 _ = stack zeros
  rw [stack]
  congr 1
  funext j
  simp only [zeros,dite_eq_ite,ite_self]
  change Cell.data 0 _ = Cell.data 0 _
  congr 1
  funext k
  rcases k with _|⟨_|k⟩
  · change Cell.data 0 _ = Cell.data 0 _
    congr 1
    funext l
    rcases l with _|⟨_|l⟩ <;> rfl
  · change Cell.data 0 _ = Cell.data 0 _
    congr 1
    funext l
    rcases l with _|⟨_|l⟩ <;> rfl
  · rfl

end Task

end BaseDot

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
