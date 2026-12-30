module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameCalls

@[expose] public section
/-! Input layouts of the monomorphized verifier. Both schedules have a first stage. Proof lengths remain
arbitrary. The full backing functions and auxiliary values are carried
through the checks. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}
variable {H : Type}

structure Slice (X : Type) where
  len : Nat
  get : Nat → Cell X

def Slice.cell (v : Slice X) : Cell X := .vector v.len v.get

def triple (x y z : Cell X) : Cell X := .data 0 fun
  | 0 => x
  | 1 => y
  | 2 => z
  | _ => .empty

structure Layer (X : Type) where
  width : Nat
  rows : Nat
  samples : Nat
  draws : Nat
  plan : Nat → Cell X

def Layer.cell (s : Layer X) : Cell X := .data 0 fun
  | 0 => .data 0 fun j => if j = 0 then .word s.width else s.plan j
  | 1 => .word s.rows
  | 2 => .word s.samples
  | 3 => .word s.draws
  | _ => .empty

structure Round (X : Type) where
  answers : Slice X
  polys : Slice X
  opening : Cell X

def Round.cell (r : Round X) : Cell X :=
  triple r.answers.cell r.polys.cell r.opening

structure Args (X : Type) where
  links : Nat
  stage : Nat → Layer X
  tag : Cell X
  root : Cell X
  weights : Slice X
  digest : Cell X
  targets : Slice X
  roots : Slice X
  size : Nat
  round : Nat → Round X
  last : Slice X

def Args.init (a : Args X) (h : H) : Locals X H :=
  ⟨fun
    | 1 => .pair (.vector (a.links+1) (fun i => (a.stage i).cell)) a.tag
    | 2 => a.root
    | 3 => .pair a.weights.cell a.digest
    | 4 => a.targets.cell
    | 5 => triple a.roots.cell (.vector a.size (fun i => (a.round i).cell)) a.last.cell
    | _ => .empty,
    h⟩

def follow (vm : Machine X H) (pc : Nat) (m : Locals X H) (n : Nat) :=
  (machine vm).run verify (.atBlock pc m) n

def after (vm : Machine X H) (pc : Nat) (m : Locals X H) (n : Nat) : Locals X H :=
  match follow vm pc m n with
  | .atBlock _ mem => mem
  | _ => m

def accepts (vm : Machine X H) (pc : Nat) (m : Locals X H) (h : H) :=
  (machine vm).reaches verify (.atBlock pc m) (.flag true) h

theorem along {vm : Machine X H} {pc next : Nat} {m : Locals X H} {h : H} (n : Nat)
    (eq : follow vm pc m n = .atBlock next (after vm pc m n)) :
    accepts vm pc m h ↔ accepts vm next (after vm pc m n) h := by
  unfold accepts
  rw [Machine.advance _ n]
  exact iff_of_eq (congrArg (fun o => (machine vm).reaches verify o (.flag true) h) eq)

theorem rejects {vm : Machine X H} {pc : Nat} {m : Locals X H} {h : H} (n : Nat)
    (eq : follow vm pc m n = .returned (.flag false) m.state) :
    ¬accepts vm pc m h := by
  unfold accepts
  rw [Machine.advance _ n]
  unfold follow at eq
  rw [eq,Machine.returned_iff]
  simp

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
