module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeKeccakInit
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeKeccakGates
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeKeccakSpec
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeKeccak
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeBorrow

@[expose] public section
/-! Control flow for the 24 round constants, including the last
unsuccessful iterator read and the borrowed state at return. -/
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

def machine (g : Gates) : VM Word :=
  ⟨globals,fun id xs m => match id,xs with
    | 805,[.vector n f] => some (.iter n f 0,m)
    | 806,[.ptr k] => do
      let .iter n f j := m.slots k | none
      let v := advanceValue n f j
      some (v.1,m.write k v.2)
    | _,_ => (dispatch g id xs).map (·,m)⟩

def vm := machine logic
def p := Code.keccakEight

def saved (s : Matrix) (j : ℕ) : Live (Data Word) :=
  [(1,.ptr 423),(4,iter j),(423,packed s)]

def start (s : Matrix) (j : ℕ) : Frame Word := ⟨3,saved s j,()⟩

def active (s : Matrix) (j : ℕ) : Frame Word :=
  ⟨7,(5,.present (.word (rc j))) :: saved s (j+1),()⟩

def done (s : Matrix) : Frame Word := ⟨6,[(423,packed s)],()⟩

variable (s : Matrix)

theorem enter : (start s 0).has
    (Code.invoke vm p 2 (Code.external p [Code.borrow p] (packed s)) ()) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem take {j : ℕ} (h : j < 24) : Path vm p (start s j) 2 (active s j) := by
  intro b
  let m := (start s j).before vm p b 0
  have step : vm.run p ((start s j).start b) 1 =
      .atBlock 5 ((m.write 4 (advanceValue 24 cells j).2).write 5 (advanceValue 24 cells j).1) := rfl
  rw [advance_eq h] at step
  rw [show 2 = 1+1 by rfl,Machine.run_add,step]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem exhausted : Path vm p (start s 24) 2 (done s) := by
  intro b
  exact ⟨rfl,rfl,rfl,trivial⟩

theorem observe (b : Store Word) :
    Code.observe vm p ((done s).start b) =
      some (.data 0 (fun _ => .empty),packed s,()) := by
  rfl

end Keccak

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
