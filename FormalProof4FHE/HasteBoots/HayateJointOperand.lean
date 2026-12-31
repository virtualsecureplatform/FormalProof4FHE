module
public import FormalProof4FHE.HasteBoots.HayateJointHop

@[expose] public section
/-! Separate evaluation of a direct call's operands from
application of its handler. This permits rewriting wrapping usize
arithmetic before performing a bounds check. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section

open HayateRustUllbc
open HayateSwitch.Source
set_option maxRecDepth 36000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 1024

namespace Library

variable {X H : Type}


namespace Code

def direct (g : Bank X) (m : Locals X H) : End → Option (Nat × Nat × Nat × List (Cell X))
  | .call ⟨.slot dst _,.direct id _,xs⟩ pc _ =>
      some (pc,dst,id,xs.map (Bank.operand g m.slots))
  | _ => none

def exit (c : Code X H) (pc : Nat) : End :=
  match c.body.blocks.find? (fun z => z.number == pc) with
  | some z => z.exit
  | none => .abort false

variable {s : Site X H} {b : Bank X} {c : Code X H}
    {args : List (Cell X)} {pc id dst : Nat} {ans : Cell X} {m : Locals X H}

theorem pending (n k : Nat)
    (prev : c.run s b n = .atBlock k (c.atSite s b n)) :
    c.run s b (n+1) = c.vm.finish (c.before s b n k) (c.exit k) := by
  change c.vm.next c.body (c.run s b n) = _
  rw [prev,Machine.next,before,exit]
  cases c.body.blocks.find? (fun z => z.number == k) <;> rfl

theorem direct_ok (vm : Machine X H) {mem : Locals X H} {e : End}
    (operands : direct vm.globals mem e = some (pc,dst,id,args))
    (call : vm.call id args mem = some (ans,m)) :
    vm.finish mem e = .atBlock pc (m.write dst ans) := by
  unfold direct at operands
  split at operands
  · simp only [Option.some.injEq,Prod.mk.injEq] at operands
    rcases operands with ⟨rfl,rfl,rfl,rfl⟩
    rw [Machine.finish,call]
    rfl
  contradiction

theorem call (n k : Nat)
    (prev : c.run s b n = .atBlock k (c.atSite s b n))
    (inputs : direct c.vm.globals (c.before s b n k) (c.exit k) = some (pc,dst,id,args))
    (ok : c.vm.call id args (c.before s b n k) = some (ans,m)) :
    c.run s b (n+1) = .atBlock pc (m.write dst ans) := by
  rw [pending n k prev]
  exact direct_ok c.vm inputs ok

end Code
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
