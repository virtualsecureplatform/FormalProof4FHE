module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeKeccakReturn
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeKeccakKernel
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeLibrary

@[expose] public section
/-! Replace the permutation service by a complete run of the extracted
function. Its 25 output words agree on every lane with the mathematical
kernel. A stopped run has no output. -/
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

attribute [local irreducible] rounds f1600 run Machine.run

theorem word_eq (s : Matrix) {q : ℕ} (h : q < 25) :
    rounds s 24 q = kernel.step s q := by
  funext i
  rw [Kernel.step,dite_eq_left h]
  exact congrFun (lane_final s i) ⟨q,h⟩

/-- The frame stores a total indexing function. Repacking a 25-word
array resets only the inaccessible tail of that function. -/
def unpack (f : Store Word) : Matrix := getSIMD kernel ∘ f

def repack : V Word → Option (V Word)
  | .vector 25 f => some (packed fun q =>
      if q < 25 then unpack f q else fun _ => kernel.zero)
  | _ => none

theorem repack_eq (s : Matrix) :
    repack (packed (rounds s 24)) = some (packed (kernel.step s)) := by
  rw [packed,repack]
  apply congrArg some
  apply congrArg packed
  funext q
  change (if q < 25 then rounds s 24 q else fun _ => kernel.zero) = _
  by_cases h : q < 25
  · rw [ite_eq_left h,word_eq s h]
  · rw [ite_eq_right h]
    funext l
    rw [Kernel.step,dite_eq_right h]

def service : V Word → Option (V Word)
  | .vector 25 f => do
    let (_,out,_) ← run (packed (unpack f))
    repack out
  | _ => none

theorem service_eq : service = permute kernel := by
  funext v
  unfold service
  split
  · rename_i f
    rw [run_eq]
    exact repack_eq (unpack f)
  · rename_i neq
    unfold permute
    split
    · exact (neq _ rfl).elim
    · rfl

def install (u : VM Word) : VM Word :=
  ⟨u.globals,fun id xs m => match id,xs with
    | 735,[.ptr a] => (service (m.slots a)).map fun state => (.empty,m.write a state)
    | _,_ => u.call id xs m⟩

theorem install_eq (u : VM Word)
    (site : ∀ a m, u.call 735 [.ptr a] m = common kernel 735 [.ptr a] m) :
    install u = u := by
  unfold install
  rw [service_eq]
  cases u with
  | mk gl cb =>
    congr 1
    funext id xs m
    split
    · exact (site _ _).symm
    · rfl

end Keccak

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
