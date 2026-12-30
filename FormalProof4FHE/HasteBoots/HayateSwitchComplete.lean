module
public import FormalProof4FHE.HasteBoots.HayateSwitchHonest
public import FormalProof4FHE.HasteBoots.HayateSwitchBase

@[expose] public section
/-! An explicit honest strategy for every schedule. The completeness argument requires neither a list hypothesis nor a good setup. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Plan
variable {E : Type} [Field E] {p q : Plan E}

theorem correct_batch {u : p.State} {a : p.Message} (ok : u.Honest a)
    (l : Layout p q) (ids : p.Draws) (β : p.Coeff ids) :
    total (split l (u.reduced ids β).w) (split l a) = (u.reduced ids β).v := by
  rw [split_dot]
  exact Eqn.complete (u.constraints ids) β a (ok.check ids)

namespace Route


def honest : {p : Plan E} → (s : Route p) → p.State → p.Message → s.Strategy
  | _,.last _,_,a => a
  | _,@Route.step _ _ _ q l tail,u,a =>
    let b := split l a
    let y := q.encode b
    (y, fun z =>
      let r := read q.e z b
      (r, fun ids β =>
        let w := split l (u.reduced ids β).w
        (honestPolys w b, fun γ =>
          let v := dot (collapse γ w) (collapse γ b)
          tail.honest (nextState l u y z r ids β γ v) (collapse γ b))))

variable [Fintype E]

theorem perfect (s : Route p) (u : p.State) (a : p.Message) (h : u.Honest a) :
    (s.run (s.honest u a) u).Perfect := by
  induction s with
  | last => exact fun ids => h.check ids
  | @step p q l tail ih =>
    rw [run,honest,Game.Perfect]
    intro z
    let b := split l a
    let y := q.encode b
    let r := read q.e z b
    dsimp only
    rw [switchAt,Game.Perfect]
    intro ids
    rw [Game.Perfect]
    intro β
    let w := split l (u.reduced ids β).w
    refine perfect_rounds w b (correct_batch h l ids β) _ ?_
    intro γ
    exact ih (nextState l u y z r ids β γ (dot (collapse γ w) (collapse γ b)))
      (collapse γ b) (after_honest q z b (collapse γ w) γ)

def prover (s : Route p) (b : Table p.Input p.d E) (w : p.Message) : s.Opening :=
  fun z =>
    let r := read p.e z b
    (r, fun γ => s.honest (p.afterFold z (p.encode b) r w γ (dot w (collapse γ b))) (collapse γ b))

theorem complete (s : Route p) (b : Table p.Input p.d E) (w : p.Message) :
    (s.verify (p.encode b) w (targets w b) (s.prover b w)).Perfect := by
  rw [verify,Game.Perfect]
  intro z
  refine perfect_rows _ fun γ => ?_
  rw [← targets_eq]
  exact perfect _ _ _ (after_honest p z b w γ)

end Route

open NativeFields HayateDesign
theorem complete_base [Fintype E] [Algebra Goldilocks E]
    {g : Fin 6 → Goldilocks} {a : Setup} {i : Fin 6}
    (s : Route (plan (E := E) g a i)) (b : BaseTable i) (w : Input i → E) :
    (s.verify (embed E (baseWord g a i b)) w (targets w (embed E b))
      (s.prover (embed E b) w)).prob = 1 := by
  have eq : embed E (baseWord g a i b) = (plan g a i).encode (embed E b) :=
    funext fun j => (bundle_base b j).symm
  erw [eq]
  exact (s.complete _ _).certain


end
end FormalProof4FHE.HasteBoots.HayateSwitch
