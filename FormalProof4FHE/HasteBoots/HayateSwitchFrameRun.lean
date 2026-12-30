module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameEval

@[expose] public section
/-! Normal execution of the extracted blocks. An unsupported exit,
failed assertion or unavailable call has no normal successor. Calls may
return an updated bank and an auxiliary state, for example a hash log. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}
variable {H : Type}

structure Locals (X H : Type) where
  slots : Bank X
  state : H

abbrev Calls (X H : Type) := Nat → List (Cell X) → Locals X H → Option (Cell X × Locals X H)

structure Machine (X H : Type) where
  globals : Bank X
  call : Calls X H

inductive Progress (X H : Type) where
  | atBlock (pc : Nat) (mem : Locals X H)
  | returned (answer : Cell X) (state : H)
  | stopped

namespace Machine

def branch (arms : List (Nat × Nat)) (fallback tag : Nat) : Nat :=
  match arms with
  | [] => fallback
  | (n,i)::xs => if tag = n then i else branch xs fallback tag

/-- Service numbers outside the range of declaration IDs on the
checked 64-bit target. The callee table supplies the concrete Fn and FnMut
implementations of the closure used in the current body. -/
def fnMut : Nat := 2^64
def fnShared : Nat := 2^64 + 1

variable (vm : Machine X H)

def finish (m : Locals X H) : End → Progress X H
  | .ret => .returned (m.slots 0) m.state
  | .jump next | .drop _ _ next _ => .atBlock next m
  | .check cond expected _ next _ =>
    match Bank.operand vm.globals m.slots cond with
    | .flag b => if b = expected then .atBlock next m else .stopped
    | _ => .stopped
  | .call ⟨.slot n _,.direct id _,args⟩ next _ =>
    match vm.call id (args.map (Bank.operand vm.globals m.slots)) m with
    | some (v,m') => .atBlock next {m' with slots := m'.slots.put n v}
    | none => .stopped
  | .call ⟨.slot n _,.trait 5 0 _,args⟩ next _ =>
    match vm.call fnMut (args.map (Bank.operand vm.globals m.slots)) m with
    | some (v,m') => .atBlock next {m' with slots := m'.slots.put n v}
    | none => .stopped
  | .call ⟨.slot n _,.trait 43 0 _,args⟩ next _ =>
    match vm.call fnShared (args.map (Bank.operand vm.globals m.slots)) m with
    | some (v,m') => .atBlock next {m' with slots := m'.slots.put n v}
    | none => .stopped
  | .bool cond yes no =>
    match Bank.operand vm.globals m.slots cond with
    | .flag b => .atBlock (if b then yes else no) m
    | _ => .stopped
  | .switchInt cond arms fallback =>
    match Bank.operand vm.globals m.slots cond with
    | .word v => .atBlock (branch arms fallback v) m
    | _ => .stopped
  | _ => .stopped

def block (b : BasicBlock) (m : Locals X H) :=
  vm.finish {m with slots := Bank.update vm.globals m.slots b.body} b.exit

def next (p : Body) : Progress X H → Progress X H
  | .atBlock i m =>
    match p.blocks.find? (fun b => b.number == i) with
    | some b => vm.block b m
    | none => .stopped
  | o => o

def run (p : Body) (o : Progress X H) : Nat → Progress X H
  | 0 => o
  | n+1 => vm.next p (run p o n)

def reaches (p : Body) (o : Progress X H) (v : Cell X) (h : H) :=
  ∃ n, vm.run p o n = .returned v h

variable {p : Body} {o : Progress X H} {v : Cell X} {h : H}

theorem run_add (n k : Nat) : vm.run p o (n+k) = vm.run p (vm.run p o n) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ,run,run,ih]

theorem returned (n : Nat) : vm.run p (.returned v h) n = .returned v h := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run,ih]; rfl

theorem advance (n : Nat) : vm.reaches p o v h ↔ vm.reaches p (vm.run p o n) v h := by
  constructor
  · rintro ⟨k,eq⟩
    refine ⟨k,?_⟩
    rw [← run_add,Nat.add_comm,run_add,eq,returned]
  rintro ⟨k,eq⟩
  exact ⟨n+k,by rw [run_add]; exact eq⟩

theorem returned_iff {w : Cell X} {t : H} :
    vm.reaches p (.returned w t) v h ↔ w = v ∧ t = h := by
  constructor
  · rintro ⟨k,eq⟩
    rw [returned] at eq
    exact Progress.returned.inj eq
  rintro ⟨rfl,rfl⟩
  exact ⟨0,rfl⟩

end Machine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
