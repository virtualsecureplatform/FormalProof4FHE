module
public import FormalProof4FHE.HasteBoots.HayateSwitchNames

@[expose] public section
/-! Erase the current phase before choosing a prefix representative. Equal
registered names need only determine the same prefix after replaying the
other phases. The erasure protects even malformed submissions. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace PublicCoin

namespace Dialogue

variable {Y : Type} [Fintype Y] {D R n : ℕ}
namespace Names

variable {Z : Type} {M : Type*} {p : Dialogue Y D R} (c : Names p Z M)
variable [Zero Y]


def priorTable (i : ℕ) (f : Option Z → Y) (z : Z) :=
  if c.atLevel i (some z) then 0 else f (some z)

theorem stable (i : ℕ) (f g : Option Z → Y)
    (same : ∀ z, ¬c.atLevel i z → f z = g z) :
    c.priorTable i f = c.priorTable i g := by
  funext z
  unfold priorTable
  split
  · rfl
  · exact same _ (by assumption)

def pick (i : ℕ) (f : Option Z → Y) (m : M) : Option Z :=
  (p.locate (c.play m) (c.priorTable i f ∘ c.name m) i).bind fun t =>
    if c.valid m t ∧ p.depth t = i then some (c.name m t) else none

theorem inside (i : ℕ) (f : Option Z → Y) (m : M) : c.atLevel i (c.pick i f m) := by
  unfold pick
  cases p.locate (c.play m) (c.priorTable i f ∘ c.name m) i with
  | none => trivial
  | some t =>
    rw [Option.bind_some]
    split
    · rename_i h
      exact ⟨m,t,h.1,rfl,h.2⟩
    · trivial

theorem causal (i : ℕ) (f g : Option Z → Y)
    (same : ∀ z, ¬c.atLevel i z → f z = g z) : c.pick i f = c.pick i g := by
  funext m
  unfold pick
  rw [c.stable i f g same]

def possible (prior : Z → Y) (z : Option Z) :=
  ∃ t : p.Addr, ∃ m, c.valid m t ∧ some (c.name m t) = z ∧
    p.matchesPrefix (prior ∘ c.name m) t

def test (i : Fin n) (f : Option Z → Y) (z : Option Z) : Y → Prop :=
  if h : c.possible (c.priorTable i.val f) z then p.bad n h.choose else fun _ => False

theorem independent (i : Fin n) (f g : Option Z → Y)
    (same : ∀ z, ¬c.atLevel i.val z → f z = g z) : c.test i f = c.test i g := by
  funext z
  unfold test
  rw [c.stable _ _ _ same]

theorem small_test (i : Fin n) (f : Option Z → Y) (z : Option Z) :
    (univ.filter (c.test i f z)).card * R ≤ Fintype.card Y := by
  unfold test
  split
  · exact p.small _ _
  · refine (Nat.mul_le_mul_right R (card_eq_zero.mpr ?_).le).trans (by simp)
    exact eq_empty_iff_forall_notMem.mpr fun _ h => (mem_filter.mp h).2

theorem reconstruct (i : Fin n) (f : Option Z → Y) (m : M)
    (ok : c.reached n f m) {t : p.Addr}
    (loc : p.locate (c.play m) (fun a => f (some (c.name m a))) i.val = some t) :
    c.pick i.val f m = some (c.name m t) ∧
    c.test i f (some (c.name m t)) = p.bad n t := by
  have valid := ok i.val i.isLt _ loc
  have recovered :
      p.locate (c.play m) (c.priorTable i.val f ∘ c.name m) i.val = some t := by
    refine (p.replay _ i.val (fun a => f (some (c.name m a))) _ ?_).symm.trans loc
    intro j hj u hu
    have earlier : p.depth u < i.val := (p.located _ _ _ hu).1.trans_lt hj
    exact (ite_eq_right (c.prior (ok j (hj.trans i.isLt) _ hu) earlier)).symm
  obtain ⟨depth,consistent⟩ := p.located _ _ _ recovered
  constructor
  · simp [pick,recovered,valid,depth]
  · have yes : c.possible (c.priorTable i.val f) (some (c.name m t)) :=
      ⟨t,m,valid,rfl,consistent⟩
    rw [test,dite_eq_left yes]
    obtain ⟨u,vu,eq,h⟩ := yes.choose_spec
    rw [c.unique _ u yes.choose m t vu valid (Option.some.inj eq) h consistent]

theorem detected (hp : Protected n p) (f : Option Z → Y) (m : M) (hw : c.event n f m) :
    ∃ i : Fin n, c.test i f (c.pick i.val f m) (f (c.pick i.val f m)) := by
  obtain ⟨i,hi,t,loc,_,hit⟩ := p.cover hp _ _ hw.1
  obtain ⟨picked,eq⟩ := c.reconstruct ⟨i,hi⟩ f m hw.2 loc
  refine ⟨⟨i,hi⟩,?_⟩
  rw [picked,eq]
  exact hit

end Names

end Dialogue

end PublicCoin

end
end FormalProof4FHE.HasteBoots.HayateSwitch
