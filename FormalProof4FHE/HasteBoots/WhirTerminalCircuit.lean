module
public import FormalProof4FHE.HasteBoots.WhirGkrTerminal

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirTerminalCircuit
open WhirOtp (Memory)
open WhirAuxBuilder (Linear patchedRow)
open WhirLookupRegistration (Setup)
open WhirLookupLayout (slots)
open WhirGkrCircuit (Plan full spec design)
open WhirGkrTerminal (Data Test size offset equation Valid)
open WhirGkrLayout (Chain)
open WhirMultiplicity (circuit equations)
noncomputable section

variable {s br ks : Setup} {n m k : ℕ}

def beginAt (c : Chain s n m) := c.stage.loc.eqBase + 3*slots s.keys + 2*s.layers

/-- The multiplicity equation follows the projection, alias and terminal equations. -/
structure Region (c : Chain s n m) where
  data : Data s
  endAt : beginAt c + size data = c.stage.mult.val

variable {c : Chain s n m} (b : Region c)
def pos (t : Test b.data) : Fin n :=
  ⟨beginAt c + offset b.data t,
    (Nat.add_lt_add_left (WhirGkrTerminal.small b.data t) _).trans_le
      (b.endAt.le.trans c.stage.mult.isLt.le)⟩

theorem inside (t : Test b.data) :
    c.stage.loc.eqBase ≤ (pos b t).val ∧ beginAt c ≤ (pos b t).val ∧
      (pos b t).val < c.stage.mult.val := by
  have e := b.endAt
  have h := WhirGkrTerminal.small b.data t
  simp only [pos]
  have le : c.stage.loc.eqBase ≤ beginAt c := by unfold beginAt; omega
  omega

theorem injective : Function.Injective (pos b) := by
  intro i j e
  exact WhirGkrTerminal.unique b.data (Nat.add_left_cancel (congrArg Fin.val e))

structure Layout (br ks : Setup) (n m k : ℕ) where
  plan : Plan br ks n m k
  left : Region plan.left
  right : Region plan.right

variable (l : Layout br ks n m k)
abbrev Tests := Test l.left.data ⊕ Test l.right.data
def location : Tests l → Fin n := Sum.elim (pos l.left) (pos l.right)
def row : Tests l → Linear m :=
  Sum.elim (equation l.plan.left l.left.data) (equation l.plan.right l.right.data)

theorem distinct : Function.Injective (location l) := by
  refine WhirTopCircuit.separate (injective l.left) (injective l.right) ?_
  intro i j
  exact ne_of_lt (((inside l.left i).2.2.trans l.plan.equations).trans_le (inside l.right j).1 :
    (pos l.left i).val < (pos l.right j).val)

def table := Function.extend (location l) (row l)
  (fun i => Linear.mk (l.plan.template.equations i) (l.plan.template.aux i) (l.plan.template.gate i))

def built : Plan br ks n m k :=
  { l.plan with template := { l.plan.template with
      equations := fun i => (table l i).row
      aux := fun i => (table l i).aux
      gate := fun i => (table l i).gate } }

theorem bounds (i : Tests l) :
    let x := (location l i).val
    (beginAt l.plan.left ≤ x ∧ x < l.plan.left.stage.mult.val) ∨
    (beginAt l.plan.right ≤ x ∧ x < l.plan.right.stage.mult.val) := by
  cases i with
  | inl i => exact .inl (inside l.left i).2
  | inr i => exact .inr (inside l.right i).2

theorem untouched (i : Tests l) : ¬ ∃ j, (full (built l)).pos j = location l i := by
  have bound := bounds l i
  dsimp only [beginAt] at bound
  have ord := l.plan.equations
  have lm := l.plan.left.equations
  rintro ⟨(⟨r,j⟩|⟨r,j⟩)|(⟨r,j⟩|⟨r,j⟩),eq⟩
  all_goals
    have e := congrArg Fin.val eq
    have hr := r.isLt
    have hj := j.isLt
  · change l.plan.left.stage.loc.eqBase + 3*r.val + j.val = (location l i).val at e
    omega
  · change l.plan.right.stage.loc.eqBase + 3*r.val + j.val = (location l i).val at e
    omega
  · change l.plan.left.stage.loc.eqBase + 3*slots br.keys + 2*r.val + j.val = (location l i).val at e
    omega
  · change l.plan.right.stage.loc.eqBase + 3*slots ks.keys + 2*r.val + j.val = (location l i).val at e
    omega

theorem installed (i : Tests l) :
    (circuit (spec (built l))).equations (location l i) = (row l i).row := by
  have h := bounds l i
  dsimp only [beginAt] at h
  have ord := l.plan.equations
  have rm := l.plan.right.equations
  have ne1 : location l i ≠ (spec (built l)).brIndex := by
    change location l i ≠ l.plan.left.stage.mult
    omega
  have ne2 : location l i ≠ (spec (built l)).ksIndex := by
    change location l i ≠ l.plan.right.stage.mult
    omega
  change equations (spec (built l)) _ = _
  rw [equations,ite_eq_right ne1,ite_eq_right ne2]
  change (patchedRow (full (built l)) (WhirTopCircuit.base (design (built l))) _).row = _
  rw [patchedRow,Function.extend_apply' _ _ _ (untouched l i)]
  change (table l (location l i)).row = _
  rw [table,(distinct l).extend_apply]

theorem terminal (a g : Memory)
    (zero : ∀ i, ((circuit (spec (built l))).equations i).value a g = 0) :
    Valid l.plan.left l.left.data a ∧ Valid l.plan.right l.right.data a := by
  have ok (i : Tests l) : WhirAuxBuilder.value a g (row l i) = 0 := by
    have h := zero (location l i)
    rw [installed] at h
    exact h
  exact ⟨WhirGkrTerminal.verified _ _ a g (fun t => ok (.inl t)),
    WhirGkrTerminal.verified _ _ a g (fun t => ok (.inr t))⟩
end
end FormalProof4FHE.HasteBoots.WhirTerminalCircuit
