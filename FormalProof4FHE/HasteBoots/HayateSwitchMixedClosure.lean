module
public import FormalProof4FHE.HasteBoots.HayateSwitchPackedJoins
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeVectorBase

@[expose] public section
/-! Base-by-sextic dot products keep three separate arrays of
six registers. The from_fn adapter checks each call to the extracted
FnMut implementation with its own tuple argument. Only the reduced
lane sums become scalar output words. -/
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

open Wire (Sextic value)
open Tile (Rows row rows iter)

namespace Mixed
open Source.Code (Entry Path Total)

abbrev Limbs := Fin 6 → Tris
def zero : Limbs := fun _ => zeros

def plane (s : Limbs) (f : Tris → Reg) : V :=
  .vector 6 fun i => .custom (if h : i < 6 then f (s ⟨i,h⟩) else dup (word 0))

def low (s : Limbs) := plane s Prod.fst
def middle (s : Limbs) := plane s (fun x => x.2.1)
def high (s : Limbs) := plane s (fun x => x.2.2)

def closure (s : Limbs) : V :=
  .data 0 fun
    | 0 => low s
    | 1 => middle s
    | 2 => high s
    | 3 => E
    | 4 => P
    | _ => .empty

def entry (f : V) (i : Fin 6) :=
  (Code.evaluate (Output.engine Output.actual) Code.avxBaseFinish 6
    [f,.pair (.word i.val) .empty]).bind asWord

def output (s : Limbs) : Sextic := fun k => horizontal (reduced (s k))

attribute [local irreducible] reduced horizontal

theorem entry_run (s : Limbs) (i : Fin 6) :
    entry (closure s) i = some (output s i) := by
  rw [entry,Output.actual_eq]
  fin_cases i <;> rfl

def generate (f : V) : Option V :=
  if ∀ i, (entry f i).isSome then some (row fun i => (entry f i).getD (word 0)) else none

theorem generate_run (s : Limbs) : generate (closure s) = some (row (output s)) := by
  simp only [generate,entry_run,Option.isSome_some,Option.getD_some,implies_true,ite_true]

theorem initial :
    let z : V := .vector 6 fun _ => .custom (dup (word 0))
    low zero = z ∧ middle zero = z ∧ high zero = z := by
  simp [low,middle,high,plane,zero,zeros]

end Mixed

end Packed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
