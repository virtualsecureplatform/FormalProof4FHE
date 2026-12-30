module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeSlice

@[expose] public section
/-! Small execution lemmas for the literal range loops and bounds
checks in the two AVX-512 adapters. A step includes the assignments
of its current block. The equalities at use sites check the original
branch or call before continuing. -/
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

abbrev Run (W : Type) := Progress (Data W) Unit

def before (vm : VM W) (p : Body) (o : Run W) : Mem W :=
  match o with
  | .atBlock pc m =>
    match p.blocks.find? (fun b => b.number == pc) with
    | some b => {m with slots := Bank.update vm.globals m.slots b.body}
    | none => m
  | _ => Code.args [] ()

variable {vm : VM W} {p : Body} {o : Run W} {n : ℕ} {e : Frame W}

theorem through (pc : ℕ) {a b : ℕ} (h : a < b)
    (check : vm.run p o 1 =
      if decide (a < b) = true then .atBlock pc (before vm p o) else .stopped)
    (rest : e.has (vm.run p (.atBlock pc (before vm p o)) n)) :
    e.has (vm.run p o (n+1)) := by
  rw [Nat.add_comm,Machine.run_add,check,ite_eq_left (decide_eq_true h)]
  exact rest

def tick (m : Mem W) (k dst pc n i : ℕ) : Run W :=
  .atBlock pc ((m.write k (advance n i).2).write dst (advance n i).1)

theorem more (k dst pc : ℕ) {i limit : ℕ} (h : i < limit)
    (check : vm.run p o 1 = tick (before vm p o) k dst pc limit i)
    (rest : e.has (vm.run p (.atBlock pc (((before vm p o).write k
      (counter (i+1) limit)).write dst (.present (.word i)))) n)) :
    e.has (vm.run p o (n+1)) := by
  rw [Nat.add_comm,Machine.run_add,check,tick,advance,ite_eq_left h]
  exact rest

theorem exhausted (k dst pc limit : ℕ)
    (check : vm.run p o 1 = tick (before vm p o) k dst pc limit limit)
    (rest : e.has (vm.run p (.atBlock pc (((before vm p o).write k
      (counter limit limit)).write dst .absent)) n)) :
    e.has (vm.run p o (n+1)) := by
  rw [Nat.add_comm,Machine.run_add,check,tick,advance,ite_eq_right (Nat.lt_irrefl _)]
  exact rest

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
