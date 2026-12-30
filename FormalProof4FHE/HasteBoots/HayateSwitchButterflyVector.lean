module
public import FormalProof4FHE.HasteBoots.HayateSwitchButterflyStores

@[expose] public section
/-! The WHIR half lengths are multiples of eight. The wrapped
index at the second loop is exactly the length, so its range iterator
is exhausted immediately. Both caller-owned slices survive return. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Butterfly
open NativeFields NativeFieldRepresentation HayateGoldSix.Simd
open Packed (E V single)
open Native (Seq)
open Source.Code (Entry Path)
open Dif.Buffers (both start invoke)

def vector (l r : V) : Option (V × V × V × Unit) :=
  match l with
  | .vector n _ => Dif.Buffers.invoke vm body (9+(13*(n/8)+6)) (args body) l r ()
  | _ => none

namespace Task
variable (t : Task)

def tail : Frame := ⟨27,[(59,iter t.n t.n),(89,t.left t.count),(90,t.right t.count)],()⟩

theorem no_tail (align : 8 ∣ t.n) (fit : t.n < 2^64) :
    PathTo (t.head t.count) 4 t.tail := by
  intro b
  let e := t.head t.count
  let m := e.before vm body b 0
  have step : vm.run body (e.start b) 1 =
      Code.resume 23 19 (if t.count < t.count then
        some (.present (.word t.count),m.write 22 (iter (t.count+1) t.count))
        else some (.absent,m)) := rfl
  rw [show 4 = 1+3 from rfl,Machine.run_add,step,ite_eq_right (lt_irrefl _)]
  refine ⟨rfl,rfl,?_,rfl,rfl,trivial⟩
  change iter ((t.count*8)%2^64) t.n = iter t.n t.n
  rw [count,Nat.div_mul_cancel align,Nat.mod_eq_of_lt fit]

theorem done (b : Bank Reg) : both vm body (vm.run body (t.tail.start b) 2) =
    some (.absent,t.left t.count,t.right t.count,()) := by
  let m := t.tail.before vm body b 0
  have step : vm.run body (t.tail.start b) 1 = Code.resume 60 31
      (if t.n < t.n then some (.present (.word t.n),m.write 59 (iter (t.n+1) t.n))
       else some (.absent,m)) := rfl
  rw [show 2 = 1+1 from rfl,Machine.run_add,step,ite_eq_right (lt_irrefl _)]
  rfl

theorem vector_eq (align : 8 ∣ t.n) (fit : t.n < 2^64) :
    vector (array t.n t.x) (array t.n t.y) =
      some (.absent,t.left t.count,t.right t.count,()) := by
  obtain ⟨b,h⟩ := Entry.restart t.enter
  obtain ⟨c,k⟩ := Entry.restart (t.loop t.count le_rfl b)
  obtain ⟨e,r⟩ := Entry.restart (t.no_tail align fit c)
  change both vm body (vm.run body t.beginAt (9+(13*t.count+6))) = _
  rw [Machine.run_add,h,Machine.run_add,k,show 6 = 4+2 from rfl,Machine.run_add,r,t.done]

end Task

end Butterfly
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
