module
public import FormalProof4FHE.HasteBoots.HayateSwitchRoute

@[expose] public section
/-! The honest sumcheck and row combination succeed for every challenge, including repeated query indices. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Plan
variable {E I J : Type} [Field E] [Fintype E] [Fintype J] {d m t : ℕ}

def Game.Perfect : Game → Prop
  | .finish p => p
  | @Game.draw X _ _ k => ∀ x : X, (k x).Perfect

theorem Game.Perfect.certain {g : Game} (h : g.Perfect) : g.prob = 1 := by
  induction g with
  | finish p =>
    have hp : p := h
    simp [Game.prob,hp]
  | @draw X _ _ k ih =>
    rw [Game.prob]
    have all (x) : (k x).prob = 1 := ih x (h x)
    simp only [all,sum_const,card_univ,nsmul_eq_mul,mul_one]
    exact div_self (by exact_mod_cast Fintype.card_ne_zero)

theorem perfect_rows (k : (Fin d → E) → Game)
    (all : ∀ γ, (k γ).Perfect) : (drawRows d k).Perfect := by
  induction d with
  | zero => exact all _
  | succ d ih => exact fun x => ih _ (fun γ => all (Fin.cons x γ))

def honestPolys : {d : ℕ} → Table J d E → Table J d E → Messages E d
  | 0,_,_ => ()
  | _+1,w,a => (polynomial w a,fun x => honestPolys (fold w x) (fold a x))

theorem perfect_rounds (w a : Table J d E) {v : E} (trueSum : total w a = v)
    (k : (Fin d → E) → E → Game)
    (all : ∀ γ, (k γ (dot (collapse γ w) (collapse γ a))).Perfect) :
    (sumRounds d v (honestPolys w a) k).Perfect := by
  induction d generalizing v with
  | zero =>
    rw [← trueSum,total_zero]
    exact all Fin.elim0
  | succ d ih =>
    subst v
    rw [sumRounds,Game.Perfect]
    intro x
    apply ih (fold w x) (fold a x) (advance_eq w a x).symm
    intro γ
    have ok := all (Fin.cons x γ)
    rwa [collapse_cons,collapse_cons] at ok

omit [Fintype E] in
theorem collapse_read (e : J → Bits m) (z : Tape m t E) (γ : Fin d → E) (a : Table J d E)
    (j : Fin t) : point e (z j) (collapse γ a) = collapse γ (read e z a) j :=
  collapse_bundle (fun i => point e (z i)) γ a j

variable {p : Plan E}

def Plan.encode (p : Plan E) (a : Table p.Input p.d E) : p.Columns :=
  fun i => bundle p.C i a

structure Plan.State.Honest (s : p.State) (a : p.Message) : Prop where
  columns : ∀ i, p.C i a = s.y i
  points : ∀ j, point p.e (s.z j) a = s.r j
  dot_eq : dot s.w a = s.v

omit [Fintype E] in
theorem after_honest (p : Plan E) (z : p.Points) (a : Table p.Input p.d E)
    (w : p.Message) (γ : Fin p.d → E) :
    (p.afterFold z (p.encode a) (read p.e z a) w γ (dot w (collapse γ a))).Honest (collapse γ a) :=
  ⟨collapse_bundle p.C γ a,collapse_read p.e z γ a,rfl⟩

omit [Fintype E] in
theorem Plan.State.Honest.check {s : p.State} {a : p.Message} (h : s.Honest a) (ids : p.Draws) :
    s.check a ids :=
  (satisfies_iff ..).mpr ⟨h.dot_eq,h.points,fun i _ => h.columns i⟩


end
end FormalProof4FHE.HasteBoots.HayateSwitch
