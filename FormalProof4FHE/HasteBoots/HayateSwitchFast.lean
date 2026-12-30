module
public import FormalProof4FHE.HasteBoots.HayateSwitchExpansion

@[expose] public section
/-! A second verifier carries the compressed residual between rounds and expands it only at the terminal table. For every strategy the full challenge tree is equal. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Plan

namespace Route
variable {E B : Type} [Field E] [Field B] [Algebra B E] {p q : Plan E}

structure Link (l : Layout p q) : Prop where
  size : p.k = 2^q.d * q.k
  cap : q.k = 2^q.m
  len : p.m = q.m + q.d
  row : l = rowMajor p q size

def Format (B : Type) [Field B] [Algebra B E] : {p : Plan E} → Route p → Type
  | _,.last p => Encoding B p
  | _,@Route.step _ _ p _ l tail => {_f : Encoding B p // Link l} × Format B tail

variable [Fintype E]

def withResidual (s : p.State) (u : Residual B p) : p.State := {s with w := u.finish}


omit [Fintype E] in
theorem value_independent (s : p.State) (u : Residual B p) (ids : p.Draws) (β : p.Coeff ids) :
    (s.reduced ids β).v = ((withResidual s u).reduced ids β).v := by
  simp only [State.reduced,State.constraints,Eqn.batch]
  apply sum_congr rfl
  rintro (_|j|i) _ <;> rfl

omit [Fintype E] in
theorem deferred_weight (s : p.State) (u : Residual B p) (f : Encoding B p)
    (ids : p.Draws) (β : p.Coeff ids) :
    (f.update u s ids β).finish = ((withResidual s u).reduced ids β).w :=
  f.update_finish u (withResidual s u) rfl ids β

def fast : {p : Plan E} → (s : Route p) → s.Format B → s.Strategy → p.State →
    Residual B p → Game
  | _,.last _,_,a,s,u => runLast (withResidual s u) a
  | _,@Route.step _ _ _ q _ tail,f,a,s,u =>
    .draw fun z : q.Points =>
      let replies := (a.2 z).1
      let after := (a.2 z).2
      switchAt (q := q) s (fun ids β => (after ids β).1) fun ids β γ v =>
        let c := f.1.val.update u s ids β
        let l := f.1.property
        tail.fast f.2 ((after ids β).2 γ) (q.afterFold z a.1 replies 0 γ v)
          (c.shrink l.size l.len γ)

theorem fast_eq (r : Route p) (f : r.Format B) (a : r.Strategy)
    (s : p.State) (u : Residual B p) :
    r.fast f a s u = r.run a (withResidual s u) := by
  induction r with
  | last => rfl
  | @step p q l tail ih =>
    rw [fast,run]
    apply congrArg Game.draw
    funext z
    dsimp only [switchAt]
    apply congrArg Game.draw
    funext ids
    apply congrArg Game.draw
    funext β
    rw [value_independent s u]
    apply congrArg (sumRounds _ _ _)
    funext γ v
    rw [ih]
    apply congrArg (tail.run _)
    simp only [withResidual,nextState,afterFold,Residual.shrink_finish _ f.1.property.cap,
      deferred_weight]
    rw [← f.1.property.row]

def verifyFast (s : Route p) (f : s.Format B) (y : p.Columns) (w : p.Message)
    (v : Bits p.d → E) (a : s.Opening) : Game :=
  .draw fun z : p.Points => drawRows p.d fun γ =>
    s.fast f ((a z).2 γ) (p.afterFold z y (a z).1 0 γ (combine γ v)) (Residual.start B w)

theorem verify_eq (s : Route p) (f : s.Format B) (y : p.Columns) (w : p.Message)
    (v : Bits p.d → E) (a : s.Opening) :
    s.verifyFast f y w v a = s.verify y w v a := by
  simp only [verifyFast,verify,fast_eq,withResidual,Residual.start_finish,afterFold]

end Route


end
end FormalProof4FHE.HasteBoots.HayateSwitch
