module
public import FormalProof4FHE.HasteBoots.HayateSwitchPackedChain
public import FormalProof4FHE.HasteBoots.HayateSwitchPackedInvariant
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeBorrow

@[expose] public section
/-! Composition through the final normal return of the extracted
Ext6Acc192x8::mac. The caller observes its own updated buffer. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 400000
set_option exponentiation.threshold 1024

namespace Packed
open NativeFields NativeFieldRepresentation
open HayateGoldSix HayateGoldSix.Simd

namespace Diagonals
open Source.Code (Path Entry)

namespace Job
variable (t : Job)

def args : List V := [Code.borrow body,array t.a,array t.b,E,B,I]
def start (s : Buffer) := Code.args (Code.external body t.args (pack s)) ()

theorem enter (s : Buffer) :
    (t.frame 0 s).has (.atBlock 0 (t.start s)) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem last (s : Buffer) (b : Bank Reg) :
    Code.observe vm body ((t.frame 36 s).start b) =
      some (.data 0 (fun _ => .empty),pack s,()) := by rfl

attribute [local irreducible] Machine.run

theorem result (s : Buffer) :
    Code.mutate vm body 216 t.args (pack s) () =
      some (.data 0 (fun _ => .empty),pack (combine s t.a t.b),()) := by
  obtain ⟨b,h⟩ := Entry.restart (t.enter s)
  obtain ⟨c,r⟩ := Entry.restart (t.through s b)
  change Code.observe vm body (vm.run body (.atBlock 0 (t.start s)) 216) = _
  rw [h,r]
  exact t.last _ c

end Job
end Diagonals

def accumulate (s : Buffer) (a b : Columns) :=
  (Code.mutate Diagonals.vm Code.avxAccumulate 216 (Diagonals.Job.mk a b).args
    (pack s) ()).map fun x => read x.2.1

attribute [local irreducible] Machine.run Code.mutate

theorem accumulate_run (s : Buffer) (a b : Columns) :
    accumulate s a b = some (combine s a b) := by
  rw [accumulate,(Diagonals.Job.mk a b).result s,Option.map_some,read_pack]

theorem accumulate_value {s : Buffer} {n : ℕ} {v : Lane → K}
    (h : Represents s n v) (lt : n < 2^20) (a b : Columns) :
    ∃ y, accumulate s a b = some y ∧
      Represents y (n+1) (fun i => v i + Wire.value (lane a i)*Wire.value (lane b i)) :=
  ⟨_,accumulate_run s a b,h.next lt a b⟩

end Packed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
