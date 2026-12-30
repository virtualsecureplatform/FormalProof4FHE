module
public import FormalProof4FHE.HasteBoots.HayateSwitchPaths
public import FormalProof4FHE.HasteBoots.HayateSwitchClaims
public import FormalProof4FHE.HasteBoots.HayateSwitchSampling

@[expose] public section
/-! Typed stage boundaries and the row-major reindexing of a folded message at the next code. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

variable {E : Type} [Field E]

structure Plan (E : Type) [Field E] where
  k : ℕ
  n : ℕ
  m : ℕ
  d : ℕ
  t : ℕ
  count : ℕ
  A : ℕ
  pos : 0 < n
  C : Fin n → (Fin k → E) →ₗ[E] E
  e : Fin k → Bits m

namespace Plan
variable (p : Plan E)

abbrev Input := Fin p.k
abbrev Col := Fin p.n
abbrev Message := p.Input → E
abbrev Columns := Table p.Col p.d E
abbrev Replies := Table (Fin p.t) p.d E
abbrev Points := Tape p.m p.t E
abbrev Draws := Fin p.count → p.Col
abbrev Coeff (ids : p.Draws) := Terms p.t (picks ids) → E

instance inhabitedCol : Nonempty p.Col := ⟨⟨0,p.pos⟩⟩

structure Law [Fintype E] (D : ℕ) : Prop where
  cap : p.A ≤ Fintype.card p.Col
  points : ∀ y : p.Columns,
    (tapes p.C p.A p.e p.t y).card * D ≤ Fintype.card p.Points
  scalar : max (M p.Col p.A) 2 * D ≤ Fintype.card E
  queries : (p.A-1)^p.count * D ≤ p.n^p.count

structure State where
  z : p.Points
  y : p.Col → E
  r : Fin p.t → E
  w : p.Message
  v : E

def afterFold (z : p.Points) (y : p.Columns) (r : p.Replies) (w : p.Message)
    (γ : Fin p.d → E) (v : E) : p.State :=
  ⟨z,collapse γ y,collapse γ r,w,v⟩

variable {p}

def State.holds (s : p.State) := Leaf p.C p.A p.e s.z s.y s.r s.w s.v

def State.constraints (s : p.State) (ids : p.Draws) :=
  claims p.C p.e s.z s.y s.r s.w s.v (picks ids)

def State.check (s : p.State) (a : p.Message) (ids : p.Draws) :=
  Satisfies p.C p.e s.z s.y s.r s.w s.v (picks ids) a

def State.reduced (s : p.State) (ids : p.Draws) (β : p.Coeff ids) :=
  Eqn.batch (s.constraints ids) β

abbrev Layout (p q : Plan E) := p.Input ≃ Bits q.d × q.Input

variable {q : Plan E}

def split (l : Layout p q) : p.Message ≃ Table q.Input q.d E where
  toFun a j r := a (l.symm (r,j))
  invFun a i := a (l i).2 (l i).1
  left_inv a := by funext i; simp
  right_inv a := by funext j r; simp

theorem split_dot (l : Layout p q) (w a : p.Message) :
    total (split l w) (split l a) = dot w a := by
  rw [dot,← Equiv.sum_comp l.symm (fun i => w i * a i),Fintype.sum_prod_type]
  rfl

def runLast (s : p.State) (a : p.Message) :=
  Game.draw fun ids : p.Draws => .finish (s.check a ids)

theorem last_sound [Fintype E] {D : ℕ} (law : p.Law D)
    {s : p.State} (wrong : ¬s.holds) (a : p.Message) :
    Bounded D 1 (runLast s a) := by
  apply step_when (s.check a)
  · intro T pass
    have h := query_error p.C p.e s.z s.y s.r s.w s.v a T pass wrong
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ h).trans law.queries
  exact fun _ h => .reject h

end Plan


end
end FormalProof4FHE.HasteBoots.HayateSwitch
