module
public import FormalProof4FHE.HasteBoots.HayateSwitchPackedCollapse

@[expose] public section
/-! Follow all five iterations and the separate sixth coordinate
of Ext6Acc192x8::finish. The first four steps allocate the output and
initialize the range. The final nine include the failed next test. -/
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
namespace Output
open Source.Code (Entry Path)

variable (s : Buffer)

def stored (s : Buffer) : ℕ → V
  | 0 => .vector 6 (fun _ => single (word 0))
  | n+1 => if h : n < 6 then
      (stored s n).replace [n] (single (result s ⟨n,h⟩))
    else stored s n

def checkpoint (n : ℕ) : Entry Reg Unit :=
  ⟨7,[(1,pack s),(2,E),(3,B),(4,P),(5,single (word 7)),
    (6,stored s n),(10,.iter 5 (fun i => .word (0+i)) n)],()⟩

attribute [local irreducible] reduced canon times addition zip horizontal

theorem enter : (checkpoint s 0).has (Code.invoke vm body 4 (args s) ()) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem cycle (n : Fin 5) :
    Path vm body (checkpoint s n.val) 16 (checkpoint s (n.val+1)) := by
  fin_cases n <;> exact fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem last (b : Bank Reg) :
    vm.run body ((checkpoint s 5).start b) 9 = .returned (stored s 6) () := by
  rfl

def unpackRow (c : V) : Sextic :=
  fun k => reg (c.part k.val) 0

theorem stored_row : unpackRow (stored s 6) = result s := by
  funext k
  fin_cases k <;> rfl

attribute [local irreducible] Machine.run

theorem through :
    Path vm body (checkpoint s 0) 80 (checkpoint s 5) :=
  ((((cycle s 0).trans (cycle s 1)).trans (cycle s 2)).trans (cycle s 3)).trans (cycle s 4)

theorem done : Code.invoke vm body 93 (args s) () = .returned (stored s 6) () := by
  obtain ⟨b,h⟩ := Entry.restart (enter s)
  obtain ⟨c,j⟩ := Entry.restart (through s b)
  rw [Code.invoke_add _ _ 4 89,h,show 89 = 80+9 from rfl,Machine.run_add,j]
  exact last s c

def finish (s : Buffer) :=
  (Code.evaluate (engine actual) body 93 (args s)).map unpackRow

theorem finish_run : finish s = some (result s) := by
  rw [finish,actual_eq,Code.evaluate,Code.eval,done]
  exact congrArg some (stored_row s)

theorem finish_value {n : ℕ} {v : Lane → K} (h : Represents s n v) (cap : n ≤ 2^20) :
    (finish s).map value = some (∑ i, v i) := by
  rw [finish_run,Option.map_some,result_value h cap]

end Output

end Packed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
