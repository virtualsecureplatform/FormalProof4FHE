module
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeRun

@[expose] public section
/-! A caller-owned slot immediately follows the callee locals.
On a normal return we expose its updated value alongside the result.
No other exit can supply an observation. -/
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


def borrow (p : Body) : Cell X := .ptr p.locals.length

def external (p : Body) (xs : List (Cell X)) (v : Cell X) :=
  xs ++ List.replicate (p.locals.length - 1 - xs.length) .empty ++ [v]

def observe (vm : Machine X H) (p : Body) : Progress X H → Option (Cell X × Cell X × H)
  | .atBlock i m =>
    match p.blocks.find? (fun b => b.number == i) with
    | some ⟨_,body,.ret⟩ =>
      let bank := Bank.update vm.globals m.slots body
      some (bank 0,bank p.locals.length,m.state)
    | _ => none
  | _ => none

def mutate (vm : Machine X H) (p : Body) (n : Nat) (xs : List (Cell X)) (v : Cell X) (h : H) :=
  observe vm p (invoke vm p n (external p xs v) h)

theorem observe_next (vm : Machine X H) (p : Body) {o : Progress X H} {x v : Cell X} {s : H}
    (ok : observe vm p o = some (x,v,s)) : vm.next p o = .returned x s := by
  cases o with
  | atBlock i m =>
    cases eq : p.blocks.find? (fun b => b.number == i) with
    | none => simp [observe,eq] at ok
    | some b =>
      obtain ⟨j,body,exit⟩ := b
      cases exit <;> simp [observe,eq] at ok
      obtain ⟨rfl,rfl,rfl⟩ := ok
      rw [Machine.next,eq]
      rfl
  | _ => cases ok

theorem mutate_eval {vm : Machine X H} {p : Body} {n : Nat} {xs : List (Cell X)}
    {x v w : Cell X} {h s : H} (ok : mutate vm p n xs v h = some (x,w,s)) :
    eval vm p (n+1) (external p xs v) h = some (x,s) :=
  eval_iff.mpr (observe_next vm p ok)

end Code

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
