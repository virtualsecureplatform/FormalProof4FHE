module
public import FormalProof4FHE.HasteBoots.HayateSwitchScript

@[expose] public section
/-! All public-coin strategies induce adaptive strategies of the interactive
extraction game. The same continuation strategy works for every realized
vector of sumcheck challenges. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace PublicCoin

open Plan
set_option maxRecDepth 11000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1024

variable {Y E : Type} [Fintype Y] [Field E] [Fintype E] {p q : Plan E}
variable {T : Type}


theorem initial_agrees (d : ℕ) (src : Sampler Y (Fin d → E)) (cap : d ≤ 3)
    (k : (Fin d → E) → Script Y) (r : (Fin d → E) → T → Game)
    (ok : ∀ γ (a : (k γ).Play), ∃ b, (k γ).game a = r γ b)
    (a : (initial d src cap k).Play) :
    ∃ b : (Fin d → E) → T, (initial d src cap k).game a = drawRows d (fun γ => r γ (b γ)) := by
  cases d with
  | zero =>
    obtain ⟨b,hb⟩ := ok Fin.elim0 a
    exact ⟨fun _ => b,hb⟩
  | succ d =>
    choose b hb using fun γ => ok γ (a γ)
    exact ⟨b,congrArg (drawRows (d+1)) (funext hb)⟩

theorem rounds_agree (coin : Sampler Y E) (d : ℕ) (v : E)
    (k : (Fin d → E) → E → Script Y) (r : (Fin d → E) → E → T → Game)
    (ok : ∀ γ w (a : (k γ w).Play), ∃ b, (k γ w).game a = r γ w b)
    (a : (rounds coin d v k).Play) :
    ∃ (p : Messages E d) (b : (Fin d → E) → T),
      (rounds coin d v k).game a = sumRounds d v p (fun γ w => r γ w (b γ)) := by
  induction d generalizing v with
  | zero =>
    obtain ⟨b,hb⟩ := ok Fin.elim0 v a
    exact ⟨(),fun _ => b,hb⟩
  | succ d ih =>
    choose p b hb using fun x : E =>
      ih (advance v a.1 x) (fun γ => k (Fin.cons x γ)) (fun γ => r (Fin.cons x γ))
        (fun γ => ok (Fin.cons x γ)) (a.2 x)
    refine ⟨⟨a.1,p⟩,fun γ => b (γ 0) (Fin.tail γ),?_⟩
    refine congrArg (Game.draw (X := E)) (funext fun x => ?_)
    simp only [Fin.cons_zero,Fin.tail_cons]
    exact hb x

omit [Fintype E] in
instance has_strategy (s : Route p) : Nonempty s.Strategy := by
  induction s with
  | last p => exact ⟨(0 : p.Message)⟩
  | @step p q l tail ih =>
    have msg (d : ℕ) : Nonempty (Messages E d) := by
      induction d with
      | zero => exact ⟨()⟩
      | succ d h => exact ⟨⟨(0,0),fun _ => Classical.choice h⟩⟩
    exact ⟨⟨0,fun _ => ⟨0,fun _ _ => ⟨Classical.choice (msg q.d),fun _ => Classical.choice ih⟩⟩⟩⟩

theorem script_agrees (coin : Sampler Y E) (s : Route p) (c : Channels Y s) (u : p.State)
    (a : (script coin s c u).Play) :
    ∃ b : s.Strategy, (script coin s c u).game a = s.run b u := by
  induction s with
  | last p => exact ⟨a.1,rfl⟩
  | @step p q l tail ih =>
    let y : q.Columns := a.1
    let r : q.Points → q.Replies := fun z => (a.2 z).1
    choose msg b hb using fun (z : q.Points) (ids : p.Draws) (β : p.Coeff ids) =>
      rounds_agree coin q.d (u.reduced ids β).v
        (fun γ v => script coin tail c.2 (nextState l u y z (r z) ids β γ v))
        (fun γ v b => tail.run b (nextState l u y z (r z) ids β γ v))
        (fun γ v => ih c.2 _) ((a.2 z).2 ids β)
    refine ⟨⟨y,fun z => ⟨r z,fun ids β => ⟨msg z ids β,b z ids β⟩⟩⟩,?_⟩
    refine congrArg (Game.draw (X := q.Points)) (funext fun z => ?_)
    refine congrArg (Game.draw (X := p.Draws)) (funext fun ids => ?_)
    exact congrArg (Game.draw (X := p.Coeff ids)) (funext (hb z ids))

variable {s : Route p}

theorem Source.agrees (src : Source Y s) (y : p.Columns) (w : p.Message) (v : Bits p.d → E)
    (fail : p.Points → p.Replies → Prop) (a : (src.opening y w v fail).Play) :
    ∃ b : s.Opening, (src.opening y w v fail).game a = s.checkEvent y w v b fail := by
  let after (z : p.Points) (r : p.Replies) (γ : Fin p.d → E) :=
    p.afterFold z y r w γ (combine γ v)
  let rest (z : p.Points) (r : p.Replies) :=
    if fail z r then initial p.d src.head src.short fun γ =>
      script src.coin s src.steps (after z r γ)
    else Dialogue.finish False
  have step (z : p.Points) (r : p.Replies) (a' : (rest z r).Play) :
      ∃ b : (Fin p.d → E) → s.Strategy, (rest z r).game a' =
        if fail z r then drawRows p.d (fun γ => s.run (b γ) (after z r γ)) else .finish False := by
    revert a'
    by_cases h : fail z r
    · unfold rest
      rw [ite_eq_left h]
      simp only [ite_eq_left h]
      intro a'
      exact initial_agrees p.d src.head src.short _
        (fun γ b => s.run b (after z r γ)) (fun _ => script_agrees src.coin s src.steps _) a'
    · unfold rest
      rw [ite_eq_right h]
      simp only [ite_eq_right h]
      intro a'
      exact ⟨fun _ => Classical.choice (has_strategy s),rfl⟩
  choose b hb using fun z : p.Points => step z (a z).1 (a z).2
  exact ⟨fun z => ⟨(a z).1,b z⟩,congrArg (Game.draw (X := p.Points)) (funext hb)⟩

theorem Source.protected_opening (src : Source Y s) (y : p.Columns) (w : p.Message)
    (v : Bits p.d → E) (fail : p.Points → p.Replies → Prop) {n : ℕ}
    (h : ∀ b : s.Opening, Bounded (2^268) n (s.checkEvent y w v b fail)) :
    Dialogue.Protected n (src.opening y w v fail) := by
  intro a
  obtain ⟨b,hb⟩ := src.agrees y w v fail a
  rw [hb]
  exact h b

end PublicCoin

end
end FormalProof4FHE.HasteBoots.HayateSwitch
