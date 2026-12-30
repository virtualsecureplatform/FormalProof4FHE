module
public import FormalProof4FHE.HasteBoots.HayateSwitchPlan

@[expose] public section
/-! The child commitment and sample answers precede the parent queries. Hence one child candidate must pass all independently batched equations. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace Plan

variable {E : Type} [Field E] [Fintype E] {p q : Plan E} {D n : ℕ}
variable (l : Layout p q) (s : p.State) (y : q.Columns) (z : q.Points) (r : q.Replies)

def consistent (ids : p.Draws) :=
  Supports q.C q.A q.e z y r (fun a => s.check ((split l).symm a) ids)

def combined (ids : p.Draws) (β : p.Coeff ids) :=
  let c := s.reduced ids β
  Supports q.C q.A q.e z y r (fun a => total (split l c.w) a = c.v)

theorem query_pull (law : p.Law D) (wrong : ¬s.holds)
    (clean : Clean q.C q.A q.e z y)
    (T : Finset p.Draws) (pass : ∀ ids ∈ T, consistent l s y z r ids) :
    T.card * D ≤ Fintype.card p.Draws := by
  rcases T.eq_empty_or_nonempty with h|⟨ids,hi⟩
  · simp [h]
  obtain ⟨a,ha,_⟩ := pass ids hi
  have successes (x) (hx : x ∈ T) : s.check ((split l).symm a) x := by
    obtain ⟨b,hb,h⟩ := pass x hx
    exact (unique clean hb ha) ▸ h
  have h := query_error p.C p.e s.z s.y s.r s.w s.v ((split l).symm a) T successes wrong
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  exact (Nat.mul_le_mul_right _ h).trans law.queries

theorem batch_pull (law : q.Law D) (clean : Clean q.C q.A q.e z y)
    (ids : p.Draws) (wrong : ¬consistent l s y z r ids)
    (T : Finset (p.Coeff ids)) (pass : ∀ β ∈ T, combined l s y z r ids β) :
    T.card * D ≤ Fintype.card (p.Coeff ids) := by
  rcases T.eq_empty_or_nonempty with h|⟨β,hβ⟩
  · simp [h]
  obtain ⟨a,ha,_⟩ := pass β hβ
  have small : D ≤ Fintype.card E :=
    le_trans (Nat.le_mul_of_pos_left D (show 0 < max (M q.Col q.A) 2 by omega)) law.scalar
  refine (Nat.mul_le_mul_left _ small).trans
    ((batch_error (s.constraints ids) ((split l).symm a) (fun h => wrong ⟨a,ha,h⟩) T ?_).trans
      (le_of_eq (congrArg (@Fintype.card _) (Subsingleton.elim _ _))))
  intro γ hγ
  obtain ⟨b,hb,h⟩ := pass γ hγ
  change total (split l (s.reduced ids γ).w) b = (s.reduced ids γ).v at h
  rw [unique clean hb ha,← (split l).apply_symm_apply a,split_dot] at h
  exact h

def nextState (ids : p.Draws) (β : p.Coeff ids) (γ : Fin q.d → E) (v : E) : q.State :=
  q.afterFold z y r (collapse γ (split l (s.reduced ids β).w)) γ v

def switchAt (msg : ∀ ids : p.Draws, p.Coeff ids → Messages E q.d)
    (k : ∀ ids : p.Draws, p.Coeff ids → (Fin q.d → E) → E → Game) : Game :=
  .draw fun ids : p.Draws =>
    .draw fun β : p.Coeff ids => sumRounds q.d (s.reduced ids β).v (msg ids β) (k ids β)

theorem switch_sound (law : p.Law D) (child : q.Law D) (wrong : ¬s.holds)
    (clean : Clean q.C q.A q.e z y)
    (msg : ∀ ids : p.Draws, p.Coeff ids → Messages E q.d)
    (k : ∀ ids : p.Draws, p.Coeff ids → (Fin q.d → E) → E → Game)
    (last : ∀ ids β γ v, ¬(nextState l s y z r ids β γ v).holds → Bounded D n (k ids β γ v)) :
    Bounded D (n + q.d + 2) (switchAt (q := q) s msg k) := by
  apply step_when (consistent l s y z r) (query_pull l s y z r law wrong clean)
  intro ids h
  apply step_when (combined l s y z r ids) (batch_pull l s y z r child clean ids h)
  intro β he
  exact partial_sound child.cap child.scalar clean r (split l (s.reduced ids β).w)
    (s.reduced ids β).v he (msg ids β) (k ids β) (last ids β)

end Plan


end
end FormalProof4FHE.HasteBoots.HayateSwitch
