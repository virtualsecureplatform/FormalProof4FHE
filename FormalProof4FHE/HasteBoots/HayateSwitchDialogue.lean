module
public import FormalProof4FHE.HasteBoots.HayateSwitchGame

@[expose] public section
/-! Converting interactive bounds into local bad-answer sets. The prover can send
any message at each send node. A challenge can batch multiple consecutive
interactive draws. Exhausting a finite response counts as failure. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace PublicCoin

variable {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] {D R n : ℕ}


/-- A single oracle response can supply one or more draws. The certificate
charges the raw responses that fail decoding or fail to preserve the bound. -/
structure Request (Y X : Type) [Fintype Y] (D R : ℕ) where
  read : Y → Option X
  experiment : (X → Game) → Game
  cost : ℕ
  positive : 0 < cost
  certify : ∀ n (k : X → Game), Bounded D n (experiment k) →
    cost ≤ n ∧ (univ.filter fun y =>
      (read y).elim True fun x => ¬Bounded D (n - cost) (k x)).card * R ≤ Fintype.card Y

inductive Dialogue (Y : Type) [Fintype Y] (D R : ℕ) : Type 1 where
  | finish (p : Prop)
  | send {T : Type} [Fintype T] [Nonempty T] (k : T → Dialogue Y D R)
  | draw {X : Type} [Fintype X] [Nonempty X] (r : Request Y X D R) (k : X → Dialogue Y D R)

namespace Dialogue

def Play : Dialogue Y D R → Type
  | .finish _ => Unit
  | @Dialogue.send _ _ _ _ _ _ _ k => Σ t, (k t).Play
  | @Dialogue.draw _ _ _ _ _ _ _ _ k => ∀ x, (k x).Play

instance playable (p : Dialogue Y D R) : Nonempty p.Play := by
  induction p with
  | finish => exact ⟨()⟩
  | @send T _ _ k ih =>
    let t := Classical.arbitrary T
    exact ⟨⟨t,Classical.choice (ih t)⟩⟩
  | draw r k ih => exact ⟨fun x => Classical.choice (ih x)⟩

def game : (p : Dialogue Y D R) → p.Play → Game
  | .finish b,_ => .finish b
  | @Dialogue.send _ _ _ _ _ _ _ k,a => (k a.1).game a.2
  | @Dialogue.draw _ _ _ _ _ _ _ r k,a => r.experiment fun x => (k x).game (a x)

def Protected (n : ℕ) (p : Dialogue Y D R) := ∀ a, Bounded D n (p.game a)

theorem after_send {k : X → Dialogue Y D R}
    (h : Protected n (.send k)) (x : X) : Protected n (k x) :=
  fun a => h ⟨x,a⟩

theorem reject {b : Prop} (h : Protected n (.finish b : Dialogue Y D R)) : ¬b := by
  have g : Bounded D n (.finish b) := h ()
  cases g
  assumption

/-- Simultaneously choose a witness in every unprotected child. The
exceptional set for this one strategy covers all such children, so the
resulting test is fixed independently of the adversary and the oracle. -/
theorem after_draw {r : Request Y X D R} {k : X → Dialogue Y D R}
    (h : Protected n (.draw r k)) :
    r.cost ≤ n ∧ (univ.filter fun y =>
      (r.read y).elim True fun x => ¬Protected (n - r.cost) (k x)).card * R ≤ Fintype.card Y := by
  have witness (x : X) : ∃ a, ¬Protected (n - r.cost) (k x) →
      ¬Bounded D (n - r.cost) ((k x).game a) := by
    by_cases ok : Protected (n - r.cost) (k x)
    · exact ⟨Classical.arbitrary _,fun h => (h ok).elim⟩
    unfold Protected at ok
    obtain ⟨a,ha⟩ := not_forall.mp ok
    exact ⟨a,fun _ => ha⟩
  choose a ha using witness
  obtain ⟨cost,small⟩ := r.certify n (fun x => (k x).game (a x)) (h a)
  refine ⟨cost,(Nat.mul_le_mul_right R (card_le_card ?_)).trans small⟩
  intro y hy
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have bad := (mem_filter.mp hy).2
  revert bad
  cases r.read y with
  | none => exact id
  | some x => exact ha x

end Dialogue

end PublicCoin

end
end FormalProof4FHE.HasteBoots.HayateSwitch
