module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameCalls

@[expose] public section
/-! Normal return of a verifier helper under the same block
semantics as the top level. The iteration count is a witness. Once
a result is returned it cannot change on a longer run. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}
variable {H : Type}

namespace Code


def args (xs : List (Cell X)) (h : H) : Locals X H :=
  ⟨fun
    | 0 => .empty
    | i+1 => xs[i]?.getD .empty,h⟩

def invoke (vm : Machine X H) (p : Body) (n : Nat) (xs : List (Cell X)) (h : H) :=
  vm.run p (.atBlock 0 (args xs h)) n

def eval (vm : Machine X H) (p : Body) (n : Nat) (xs : List (Cell X)) (h : H) :
    Option (Cell X × H) :=
  match invoke vm p n xs h with
  | .returned x s => some (x,s)
  | _ => none

theorem eval_iff {vm : Machine X H} {p : Body} {n : Nat} {xs : List (Cell X)}
    {h u : H} {z : Cell X} :
    eval vm p n xs h = some (z,u) ↔ invoke vm p n xs h = .returned z u := by
  unfold eval
  cases invoke vm p n xs h <;> simp

theorem exact_result {vm : Machine X H} {p : Body} {n : Nat} {xs : List (Cell X)}
    {h u : H} {z : Cell X} (eq : eval vm p n xs h = some (z,u)) (y : Cell X) (s : H) :
    vm.reaches p (.atBlock 0 (args xs h)) y s ↔ z = y ∧ u = s := by
  have result := eval_iff.mp eq
  unfold invoke at result
  rw [Machine.advance _ n,result,Machine.returned_iff]

def sexticGlobal (i : Nat) : Cell X := if i = 0 then .word 6 else .empty

def plain (call : Nat → List (Cell X) → Option (Cell X)) : Machine X Unit :=
  ⟨sexticGlobal,fun id xs m => (call id xs).map (·,m)⟩

def evaluate (vm : Machine X Unit) (p : Body) (n : Nat) (xs : List (Cell X)) :=
  (eval vm p n xs ()).map Prod.fst

/-- Locals after the straight-line portion of a block. Proofs using
this abbreviation also check the actual return of the preceding steps. -/
def before (vm : Machine X H) (p : Body) (n : Nat) (xs : List (Cell X)) (h : H) :
    Locals X H :=
  match invoke vm p n xs h with
  | .atBlock i m =>
    match p.blocks.find? (fun b => b.number == i) with
    | some b => {m with slots := Bank.update vm.globals m.slots b.body}
    | none => m
  | _ => args [] h

def resume (dst next : Nat) (r : Reply X H) : Progress X H :=
  match r with
  | some (v,m) => .atBlock next (m.write dst v)
  | none => .stopped

theorem invoke_add (vm : Machine X H) (p : Body) (n k : Nat) (xs : List (Cell X)) (h : H) :
    invoke vm p (n+k) xs h = vm.run p (invoke vm p n xs h) k :=
  vm.run_add _ _

end Code

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
