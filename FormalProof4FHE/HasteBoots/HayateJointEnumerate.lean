module
public import FormalProof4FHE.HasteBoots.HayateJointBoot

@[expose] public section
/-! Pair a stage with the correct child using the actual
enumerate iterator, wrapping usize increment, and optional slice lookup. -/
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

namespace JointVM

namespace Work

def running (w : Work X) (a : Inputs X) (i : Nat) : Live X :=
  (122,.word i)::(123,(a.stage i).cell)::w.locals a (i+1)

def selected (w : Work X) (a : Inputs X) (i : Nat) (next : Cell X) : Live X :=
  (124,next)::w.running a i

def child (w : Work X) (a : Inputs X) (i : Nat) : Live X :=
  w.selected a i (.present (a.stage (i+1)).cell)

def finalStage (w : Work X) (a : Inputs X) (i : Nat) : Live X :=
  w.selected a i .absent

def setTape (w : Work X) (t : Cell X) := {w with tape := t}

end Work

variable (srv : Service X H) (a : Inputs X) (h : H)
variable (w : Work X) (i : Nat)

theorem next (lt : i < a.links+1) :
    (program srv).leads (w.loop a i h)
      ⟨110,(118,.present (a.item i))::w.locals a (i+1),h⟩ := by
  let m := fun b => (program srv).before (w.loop a i h) b 0 109
  have test (b : Bank X) : (program srv).run (w.loop a i h) b 1 =
      resume 110 118 (if i < a.links+1
        then some (.present (a.item i),(m b).write 117 (.iter (a.links+1) a.item (i+1)))
        else some (.absent,m b)) := rfl
  simp only [ite_eq_left lt] at test
  exact Code.hop 1
    (m := fun b => ((m b).write 117 (.iter (a.links+1) a.item (i+1))).write 118
      (.present (a.item i))) test (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem choose (lt : i < a.links+1) (fit : i+1 < 2^64) :
    (program srv).leads (w.loop a i h)
      ⟨116,w.selected a i
        (if i+1 < a.links+1 then .present (a.stage (i+1)).cell else .absent),h⟩ := by
  refine (next srv a h w i lt).trans ?_
  let s : Site X H := ⟨110,(118,.present (a.item i))::w.locals a (i+1),h⟩
  let m := fun b => (program srv).before s b 2 114
  have test (b : Bank X) : (program srv).run s b 3 =
      resume 116 124 (some ((if (i+1)%2^64 < a.links+1
        then .present (a.stage ((i+1)%2^64)).cell else .absent),m b)) := rfl
  simp only [Nat.mod_eq_of_lt fit] at test
  exact Code.hop 3
    (m := fun b => (m b).write 124 (if i+1 < a.links+1
        then .present (a.stage (i+1)).cell else .absent)) test (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem have_child (lt : i < a.links) (fit : a.links < 2^64) :
    (program srv).leads (w.loop a i h) ⟨118,w.child a i,h⟩ := by
  have ok := choose srv a h w i (by omega) (by omega)
  rw [ite_eq_left (show i + 1 < a.links+1 by omega)] at ok
  exact ok.trans (Code.path 1 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩))

theorem no_child (fit : a.links+1 < 2^64) :
    (program srv).leads (w.loop a a.links h) ⟨119,w.finalStage a a.links,h⟩ := by
  have ok := choose srv a h w a.links (by omega) fit
  rw [ite_eq_right (Nat.lt_irrefl _)] at ok
  exact ok.trans (Code.path 1 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩))

end JointVM
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
