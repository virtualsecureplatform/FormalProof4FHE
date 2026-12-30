module
public import FormalProof4FHE.HasteBoots.HayateSwitchButterflyLoads

@[expose] public section
/-! Execute each extracted eight-lane helper and write to its own
slice. The subtraction uses the two saved registers after the addition
has overwritten the left block. -/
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

namespace Task
variable (t : Task) (i : ℕ)

def added := t.frame i i (i+1) 45
  [(27,.word i),(28,.custom (t.a i)),(33,.custom (t.b i)),
   (39,.subptr 89 [i]),(42,.custom (zip addition (t.a i) (t.b i)))]

def leftDone := t.frame (i+1) i (i+1) 49
  [(27,.word i),(28,.custom (t.a i)),(33,.custom (t.b i))]

def subtracted := t.frame (i+1) i (i+1) 57
  [(47,.subptr 90 [i]),(50,.custom (zip subtraction (t.a i) (t.b i)))]

theorem add : PathTo (t.loaded i) 2 (t.added i) := by
  intro b
  let m := (t.loaded i).before vm body b 1
  change Entry.has _ (Code.resume 42 45 ((Packed.basic 507
    [.custom (t.a i),.custom (t.b i),E]).map (·,m)))
  rw [Packed.addition_run]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem write_left (lt : i < t.count) : PathTo (t.added i) 1 (t.leftDone i) := by
  intro b
  let m := (t.added i).before vm body b 0
  change Entry.has _ (Code.resume 38 49
    ((store (t.left i) i (zip addition (block t.x i) (block t.y i))).map
      (fun v => (.absent,m.write 89 v))))
  rw [left,store_eq _ _ _ _ (t.footprint i lt)]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem sub : PathTo (t.leftDone i) 2 (t.subtracted i) := by
  intro b
  let m := (t.leftDone i).before vm body b 1
  change Entry.has _ (Code.resume 50 57 ((Packed.basic 550
    [.custom (t.a i),.custom (t.b i),E]).map (·,m)))
  rw [Packed.subtraction_run]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem write_right (lt : i < t.count) : PathTo (t.subtracted i) 2 (t.head (i+1)) := by
  intro b
  let e := t.subtracted i
  let m := e.before vm body b 0
  have step : vm.run body (e.start b) 1 = Code.resume 46 61
      ((store (t.right i) i (zip subtraction (block t.x i) (block t.y i))).map
        (fun v => (.absent,m.write 90 v))) := rfl
  rw [show 2 = 1+1 from rfl,Machine.run_add,step,right,store_eq _ _ _ _ (t.footprint i lt)]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem step (lt : i < t.count) : PathTo (t.head i) 13 (t.head (i+1)) :=
  ((((t.loads i lt).trans (t.add i)).trans (t.write_left i lt)).trans (t.sub i)).trans
    (t.write_right i lt)

theorem loop (le : i ≤ t.count) : PathTo (t.head 0) (13*i) (t.head i) := by
  induction i with
  | zero => exact fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ i ih =>
    rw [Nat.mul_succ]
    exact (ih (by omega)).trans (t.step i le)

end Task

end Butterfly
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
