module
public import FormalProof4FHE.HasteBoots.HayateSwitchTransfer

@[expose] public section
/-! Interactive verifier on a fixed schedule. A strategy supplies a child word before the sample draw, all its replies before the parent queries, and each quadratic message before its scalar. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Plan
variable {E : Type} [Field E] {p q : Plan E} {D : ℕ}

inductive Route {E : Type} [Field E] : Plan E → Type where
  | last (p : Plan E) : Route p
  | step {p q : Plan E} (l : Layout p q) (tail : Route q) : Route p

namespace Route

def cost : {p : Plan E} → Route p → ℕ
  | _,.last _ => 1
  | _,@Route.step _ _ _ q _ tail => cost tail + q.d + 3

def Strategy : {p : Plan E} → Route p → Type
  | _,.last p => p.Message
  | _,@Route.step _ _ p q _ tail =>
    q.Columns × (q.Points → q.Replies ×
      (∀ ids : p.Draws, p.Coeff ids → Messages E q.d × ((Fin q.d → E) → Strategy tail)))

variable [Fintype E]

def Legal (D : ℕ) : {p : Plan E} → Route p → Prop
  | _,.last p => p.Law D
  | _,@Route.step _ _ p _ _ tail => p.Law D ∧ Legal D tail

theorem law {s : Route p} (h : s.Legal D) : p.Law D := by
  cases s with
  | last => exact h
  | step => exact h.1

def run : {p : Plan E} → (s : Route p) → s.Strategy → p.State → Game
  | _,.last _,a,u => runLast u a
  | _,@Route.step _ _ _ q l tail,a,u =>
    .draw fun z : q.Points =>
      let replies := (a.2 z).1
      let after := (a.2 z).2
      switchAt (q := q) u (fun ids β => (after ids β).1) fun ids β γ v =>
        tail.run ((after ids β).2 γ) (nextState l u a.1 z replies ids β γ v)

theorem sound {s : Route p} (legal : s.Legal D)
    (a : s.Strategy) {u : p.State} (wrong : ¬u.holds) :
    Bounded D s.cost (s.run a u) := by
  induction s with
  | last => exact last_sound legal wrong a
  | @step p q l tail ih =>
    obtain ⟨this,rest⟩ := legal
    have child := law rest
    rw [run,cost]
    refine .step _ (child.points a.1) ?_
    intro z hz
    have clean : Clean q.C q.A q.e z a.1 := Classical.byContradiction fun bad =>
      hz (mem_filter.mpr ⟨mem_univ _,bad⟩)
    exact switch_sound l u a.1 z (a.2 z).1 this child wrong clean
      (fun ids β => ((a.2 z).2 ids β).1)
      (fun ids β γ v => tail.run (((a.2 z).2 ids β).2 γ)
        (nextState l u a.1 z (a.2 z).1 ids β γ v))
      (fun _ _ _ _ h => ih rest _ h)

abbrev Opening (s : Route p) := p.Points → p.Replies × ((Fin p.d → E) → s.Strategy)

def verify (s : Route p) (y : p.Columns) (w : p.Message) (v : Bits p.d → E)
    (a : s.Opening) : Game :=
  .draw fun z : p.Points => drawRows p.d fun γ =>
    s.run ((a z).2 γ) (p.afterFold z y (a z).1 w γ (combine γ v))

def TrueClaim (y : p.Columns) (w : p.Message) (v : Bits p.d → E) :=
  ∃ a ∈ parents p.C p.A y, targets w a = v

theorem opening_sound {s : Route p} (legal : s.Legal D)
    {y : p.Columns} {w : p.Message} {v : Bits p.d → E}
    (wrong : ¬TrueClaim (p := p) y w v) (a : s.Opening) :
    Bounded D (s.cost+p.d+1) (s.verify y w v a) := by
  have h := law legal
  refine .step _ (h.points y) ?_
  intro z hz
  have clean : Clean p.C p.A p.e z y := Classical.byContradiction fun bad =>
    hz (mem_filter.mpr ⟨mem_univ _,bad⟩)
  refine row_sound h.cap h.scalar clean (a z).1 w v ?_ _ (fun γ he => sound legal _ he)
  rintro ⟨b,hb,eq⟩
  exact wrong ⟨b,hb.1,eq⟩

end Route

end
end FormalProof4FHE.HasteBoots.HayateSwitch
