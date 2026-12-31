module
public import FormalProof4FHE.HasteBoots.HayateJointMachine

@[expose] public section
/-! Cut an execution at an arbitrary call site. The instruction
prefix, operand values and destination are checked by reduction. A
missing call result has no normal completion. -/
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

variable (c : Code X H)

def before (s : Site X H) (b : Bank X) (n pc : Nat) : Locals X H :=
  let m := c.atSite s b n
  match c.body.blocks.find? (fun z => z.number == pc) with
  | some z => { m with slots := Bank.update c.vm.globals m.slots z.body }
  | none => m

def sends {Y : Type} (s : Site X H) (op : Option Y) (dst : Y → Site X H) : Prop :=
  (∀ x, op = some x → c.leads s (dst x)) ∧ (op = none → c.rejects s)

variable {c} {s t u : Site X H} {v : Cell X} {h : H} {P : Prop}
    {Y Z : Type} {op : Option Y} {dst : Y → Site X H}

theorem hop (n : Nat) {m : Bank X → Locals X H}
    (step : ∀ b, c.run s b n = .atBlock t.pc (m b))
    (ok : ∀ b, t.holds (m b)) : c.leads s t :=
  fun b => ⟨n,m b,step b,ok b⟩

theorem sends.pass (r : c.sends s op dst) {y : Y} (eq : op = some y) : c.leads s (dst y) :=
  r.1 y eq

theorem sends.stop (r : c.sends s op dst) (eq : op = none) : c.rejects s := r.2 eq

theorem leads.send (l : c.leads s t) (r : c.sends t op dst) : c.sends s op dst :=
  ⟨fun x ok => l.trans (r.1 x ok),fun bad => l.reject (r.2 bad)⟩

theorem sends.agree (r : c.sends s op dst)
    (next : ∀ y, op = some y → c.agrees (dst y) (.present v) h P)
    (bad : op = none → ¬P) : c.agrees s (.present v) h P := by
  cases eq : op with
  | some y => exact (r.pass eq).agree (next y eq)
  | none => exact (r.stop eq v h).change (iff_false_intro (bad eq)).symm

theorem sends.agree_iff {Q : Y → Prop} (r : c.sends s op dst)
    (next : ∀ y, op = some y → c.agrees (dst y) (.present v) h (Q y)) :
    c.agrees s (.present v) h (∃ y, op = some y ∧ Q y) := by
  refine r.agree (fun y e => (next y e).change ?_) (fun e => ?_)
  · simp [e]
  simp [e]

theorem sends.bind {f : Y → Option Z} {g : Z → Site X H} (r : c.sends s op dst)
    (next : ∀ y, op = some y → c.sends (dst y) (f y) g) :
    c.sends s (op.bind f) g := by
  cases eq : op with
  | some y => exact (r.pass eq).send (next y eq)
  | none => exact ⟨(fun _ e => by cases e),fun _ => r.stop eq⟩

end Code
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
