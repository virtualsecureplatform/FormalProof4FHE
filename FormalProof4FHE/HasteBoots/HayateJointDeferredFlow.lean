module
public import FormalProof4FHE.HasteBoots.HayateJointDeferredMachine

@[expose] public section
/-! Track Result::Ok for unit, separately from Option returned
by the inner verifier. A missing reply and an Err both rule out Ok. -/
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


namespace Deferred

variable {c : Code X H} {s t : Site X H} {Y : Type}

def fails (c : Code X H) (s : Site X H) := ∀ h, c.agrees s .absent h False

def sends (c : Code X H) (s : Site X H) (op : Option Y) (dst : Y → Site X H) :=
  (∀ y, op = some y → c.leads s (dst y)) ∧ (op = none → fails c s)

def guard (c : Code X H) (s : Site X H) (test : Prop) (t : Site X H) :=
  (test → c.leads s t) ∧ (¬test → fails c s)

theorem unavailable (n : Nat) (eq : ∀ b, c.run s b n = .stopped) : fails c s :=
  fun _ b => iff_false_intro (Code.stopped (eq b))

theorem failure (n : Nat) {get : Nat → Cell X} {out : H}
    (eq : ∀ b, c.run s b n = .returned (.data 1 get) out) : fails c s := by
  intro h
  apply (Code.ends n eq).change
  simp [Cell.absent]

theorem fail_before (l : c.leads s t) (r : fails c t) : fails c s := fun h => l.agree (r h)

theorem sends.pass {op : Option Y} {dst : Y → Site X H} {y : Y}
    (r : sends c s op dst) (eq : op = some y) : c.leads s (dst y) := r.1 y eq

theorem sends.stop {op : Option Y} {dst : Y → Site X H}
    (r : sends c s op dst) (eq : op = none) : fails c s := r.2 eq

theorem guard.trans {p q : Prop} {u : Site X H} (l : guard c s p t) (r : guard c t q u) :
    guard c s (p ∧ q) u := by
  refine ⟨fun h => (l.1 h.1).trans (r.1 h.2),fun no => ?_⟩
  by_cases hp : p
  · exact fail_before (l.1 hp) (r.2 fun hq => no ⟨hp,hq⟩)
  exact l.2 hp

abbrev reads (srv : Service X H) (s : Site X H) (id : Nat) (args : List (Cell X))
    (k : Nat) (live : Cell X → Live X) :=
  sends (program srv) s (srv.read id args s.state) (fun p => ⟨k,live p.1,p.2⟩)

abbrev writes (srv : Service X H) (s : Site X H) (id : Nat) (r : Cell X)
    (args : List (Cell X)) (k : Nat) (live : Cell X → Cell X → Live X) :=
  sends (program srv) s (srv.modify id r args s.state)
    (fun p => ⟨k,live p.1 p.2.1,p.2.2⟩)

variable {srv : Service X H} {id k : Nat} {args : List (Cell X)}

theorem reading {live : Cell X → Live X} (n pc dest : Nat)
    (step : ∀ b, (program srv).run s b (n+1) = resume k dest
      (srv.plain id args ((program srv).before s b n pc)))
    (state : ∀ b, ((program srv).before s b n pc).state = s.state)
    (ok : ∀ b x h, Holds
      (Service.applyRead ((program srv).before s b n pc) dest x h) (live x)) :
    reads srv s id args k live := by
  constructor
  · rintro ⟨x,h⟩ eq
    refine Code.hop (n+1)
      (m := fun b => Service.applyRead ((program srv).before s b n pc) dest x h)
      (fun b => ?_) (fun b => ⟨rfl,ok b x h⟩)
    have e := step b
    rw [Service.plain,state,eq] at e
    exact e
  intro eq
  refine unavailable (n+1) (fun b => ?_)
  have e := step b
  rw [Service.plain,state,eq] at e
  exact e

theorem writing {live : Cell X → Cell X → Live X} {r : Cell X} (n pc dest p : Nat)
    (step : ∀ b, (program srv).run s b (n+1) = resume k dest
      (srv.update id p args ((program srv).before s b n pc)))
    (state : ∀ b, ((program srv).before s b n pc).state = s.state)
    (recv : ∀ b, ((program srv).before s b n pc).slots p = r)
    (ok : ∀ b x y h, Holds
      (Service.applyWrite ((program srv).before s b n pc) dest p x y h) (live x y)) :
    writes srv s id r args k live := by
  constructor
  · rintro ⟨x,y,h⟩ eq
    refine Code.hop (n+1)
      (m := fun b => Service.applyWrite ((program srv).before s b n pc) dest p x y h)
      (fun b => ?_) (fun b => ⟨rfl,ok b x y h⟩)
    have e := step b
    rw [Service.update,state,recv,eq] at e
    exact e
  intro eq
  refine unavailable (n+1) (fun b => ?_)
  have e := step b
  rw [Service.update,state,recv,eq] at e
  exact e

end Deferred
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
