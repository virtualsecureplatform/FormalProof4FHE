module
public import FormalProof4FHE.HasteBoots.HayateSwitchWideCall
public import FormalProof4FHE.HasteBoots.HayateGoldMac
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeBorrow
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeAcc

@[expose] public section
/-! Input and output slots for the four arrays in Ext6Acc160. The
wrapped diagonal has five entries. Initialization runs the derived
default body with concrete array lengths. -/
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

open HayateGoldSix.Lazy (Buffer)

def array {n : ℕ} (f : Fin n → V) : V :=
  .vector n fun i => if h : i < n then f ⟨i,h⟩ else .empty

def pack (b : Buffer) : V :=
  .data 0 fun
    | 0 => array (fun i => .wide (b.u i).1)
    | 1 => array (fun i => .word (b.u i).2)
    | 2 => array (fun i => .wide (b.w i).1)
    | 3 => array (fun i => .word (b.w i).2)
    | _ => .empty

def cell (s : V) (f i : ℕ) : V := (s.field f).part i

def index (s : V) (f i : ℕ) : Option Acc :=
  match cell s f i,cell s (f+1) i with
  | .wide x,.word y => some (x,y)
  | _,_ => none

def read (s : V) : Buffer :=
  ⟨fun k => (index s 0 k.val).getD (0,0),fun k => (index s 2 k.val).getD (0,0)⟩

theorem read_eq {s : V} {b : Buffer}
    (lo : ∀ k : Fin 6, index s 0 k.val = some (b.u k))
    (hi : ∀ k : Fin 5, index s 2 k.val = some (b.w k)) :
    read s = b := by
  change Buffer.mk _ _ = Buffer.mk b.u b.w
  congr 1
  · funext i
    rw [lo,Option.getD_some]
  · funext i
    rw [hi,Option.getD_some]

def defaults (id : ℕ) (xs : List V) : Option V :=
  match id,xs with
  | 486,[] => some (.vector 6 fun _ => .wide 0)
  | 487,[] => some (.vector 6 fun _ => .word 0)
  | 488,[] => some (.vector 5 fun _ => .wide 0)
  | 489,[] => some (.vector 5 fun _ => .word 0)
  | _,_ => none

def initial : Option Buffer :=
  (Code.evaluate (Code.plain defaults) Code.goldAccDefault 5 []).map read

theorem initial_run : initial = some empty := by
  change some (read _) = some empty
  congr 1
  apply read_eq <;> intro i <;> fin_cases i <;> rfl

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
