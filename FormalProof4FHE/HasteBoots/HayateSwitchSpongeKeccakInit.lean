module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeKeccakTables
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeKeccakConstants

@[expose] public section
/-! Evaluate the release initializer and check every accessible
u64 element. Only the iterator performs reads from this array. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

open InputIndexedOracle (Byte)
open NativeRootMessage (Digest)
open Wire
open Source.Code (Entry Path Total)
namespace Sponge
variable {W : Type}

namespace Keccak

def initialization : Option (V Word) :=
  Code.evaluate (Code.plain fun _ _ => none) Code.keccakConstants 1 []

def cells : Store Word :=
  match initialization with
  | some (.vector 24 f) => f
  | _ => fun _ => .empty

theorem initialization_eq : initialization = some (.vector 24 cells) := rfl

theorem cells_eq (j : Fin 24) : cells j.val = .word (rc j.val) := by
  fin_cases j <;> rfl

def globals : Bank (Data Word)
  | 203 => initialization.getD .empty
  | _ => .empty

def iter (j : ℕ) : V Word := .iter 24 cells j

def advanceValue (n : ℕ) (g : Store Word) (j : ℕ) : V Word × V Word :=
  if j < n then (.present (g j),.iter n g (j+1))
  else (.absent,.iter n g j)

theorem advance_eq {j : ℕ} (h : j < 24) :
    advanceValue 24 cells j = (.present (.word (rc j)), iter (j+1)) := by
  rw [advanceValue,ite_eq_left h,cells_eq ⟨j,h⟩]
  rfl

end Keccak

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
