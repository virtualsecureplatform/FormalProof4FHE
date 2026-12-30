module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameChecks

@[expose] public section
/-! Follow the slice iterator, zip and enumeration into the Rust
round length loop. The iterator really stops at the shorter input. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}
variable {H : Type} (vm : Machine X H) (a : Args X) (m : Locals X H) (t : H)

def Args.limit (a : Args X) := min (a.links+1) a.size

def Args.item (a : Args X) (i : Nat) : Cell X :=
  .pair (.word i) (.pair (a.stage i).cell (a.round i).cell)

def cursor (i : Nat) := (restore a m).write 47 (.iter a.limit a.item i)

theorem kept : Fixed a (restore a m) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem enumerate :
    let n := after vm 36 (restore a m) 6
    n.state = m.state ∧
      (accepts vm 36 (restore a m) t ↔ accepts vm 47 (cursor a n 0) t) := by
  dsimp only
  have eq : cursor a (after vm 36 (restore a m) 6) 0 = after vm 36 (restore a m) 6 := by
    let n := after vm 36 (restore a m) 6
    have ok : Fixed a n := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have it : n.slots 47 = .iter a.limit a.item 0 := rfl
    change cursor a n 0 = n
    rw [cursor,ok.id,← it]
    have idem : n.slots.put 47 (n.slots 47) = n.slots := by
      funext k
      rw [Bank.put]
      split
      · subst k
        rfl
      rfl
    exact congrArg (fun slots => Locals.mk slots n.state) idem
  rw [eq]
  exact ⟨rfl,along 6 rfl⟩

def before (vm : Machine X H) (pc : Nat) (m : Locals X H) :=
  match verify.blocks.find? (fun b => b.number == pc) with
  | some b => {m with slots := Bank.update vm.globals m.slots b.body}
  | none => m

def resume (pc dest : Nat) (answer : Reply X H) : Progress X H :=
  match answer with
  | some (v,n) => .atBlock pc (n.write dest v)
  | none => .stopped

def inspectNext (i : Nat) := before vm 47 (cursor a m i)

theorem iterator (i : Nat) :
    follow vm 47 (cursor a m i) 1 =
      resume 49 48 (moveNext (inspectNext vm a m i) 47) := by
  rfl

theorem iterator_slot (i : Nat) :
    (inspectNext vm a m i).slots 47 = .iter a.limit a.item i := rfl

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
