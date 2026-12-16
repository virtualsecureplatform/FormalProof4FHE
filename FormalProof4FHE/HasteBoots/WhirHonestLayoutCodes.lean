module
public import FormalProof4FHE.HasteBoots.WhirHonestParent

@[expose] public section
/-! Encode the four ordered groups by their predecessor maps. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestLayoutCodes
open WhirHonestLayout (Layout)
open WhirGroupSlots (Row)
open WhirHonestParent (Early)
noncomputable section

abbrev Code := Row → Row

def code (l : Layout) (i : Row) : Row := l.order i ((l.slot i).val - 1)

def head (p : Code) (i : Row) := p (p (p i))

def valid (p : Code) : Bool := decide (
  (∀ i, p (head p i) = head p i) ∧
  (∀ i j, p i = p j → i = j ∨ p i = i ∨ p j = j))

def rows : List Row := [0,1,2,3]

def codes : List Code :=
  (rows.flatMap fun a => rows.flatMap fun b => rows.flatMap fun c =>
    rows.map fun d => (![a,b,c,d] : Code)).filter valid

def shared (p : Code) := decide (head p 0 = head p 3)

set_option maxHeartbeats 1600000 in
theorem counts : codes.length = 73 ∧ (codes.filter shared).length = 42 := by decide +kernel

variable (l : Layout)

theorem width (i : Row) : (l.width i).val ≤ 4 := by
  let f : Fin (l.width i).val → Row := fun t => l.order i t.val
  have inj : Function.Injective f := by
    intro a b eq
    apply Fin.ext
    exact (l.atSlot i a.val a.isLt).symm.trans
      ((congrArg (fun r => (l.slot r).val) eq).trans (l.atSlot i b.val b.isLt))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f inj

private theorem prev (i : Row) : (l.slot i).val - 1 < (l.width i).val :=
  lt_of_le_of_lt (Nat.sub_le _ _) (l.lt i)

theorem walk (i : Row) (n : ℕ) :
    (code l)^[n] i = l.order i ((l.slot i).val - n) := by
  induction n with
  | zero => simp [l.self]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    have h := lt_of_le_of_lt (Nat.sub_le (l.slot i).val n) (l.lt i)
    unfold code
    rw [(l.same i _ h).2,l.atSlot i _ h,Nat.sub_sub]

theorem first (i : Row) : head (code l) i = l.order i 0 := by
  have h := walk l i 3
  have := width l i
  have := l.lt i
  rw [show (l.slot i).val - 3 = 0 by omega] at h
  exact h

theorem fixed (i : Row) : code l i = i ↔ (l.slot i).val = 0 := by
  constructor
  · intro h
    have e := l.atSlot i _ (prev l i)
    change (l.slot (code l i)).val = _ at e
    rw [h] at e
    omega
  · intro h
    unfold code
    rw [show (l.slot i).val - 1 = (l.slot i).val by omega,l.self]

private theorem ok : valid (code l) = true := by
  unfold valid
  apply decide_eq_true
  constructor
  · intro i
    rw [first,fixed]
    exact l.atSlot i 0 (WhirHonestLayout.zero l i)
  · intro i j h
    rw [fixed,fixed]
    by_cases a : (l.slot i).val = 0
    · exact Or.inr (Or.inl a)
    by_cases b : (l.slot j).val = 0
    · exact Or.inr (Or.inr b)
    have e := congrArg (fun x => (l.slot x).val) h
    dsimp only [code] at e
    rw [l.atSlot i _ (prev l i),l.atSlot j _ (prev l j)] at e
    have o := congrArg l.order h
    unfold code at o
    rw [(l.same i _ (prev l i)).2,(l.same j _ (prev l j)).2] at o
    left
    exact (l.self i).symm.trans (by rw [o,show (l.slot i).val = (l.slot j).val by omega,l.self])

theorem member : code l ∈ codes := by
  have all (i : Row) : i ∈ rows := by fin_cases i <;> simp [rows]
  simp only [codes,List.mem_filter,List.mem_flatMap,List.mem_map]
  refine ⟨⟨_,all (code l 0),_,all (code l 1),_,all (code l 2),_,all (code l 3),?_⟩,ok l⟩
  funext i
  fin_cases i <;> rfl

theorem together (h : ¬ Early l) : shared (code l) = true := by
  unfold Early at h
  push Not at h
  obtain ⟨j,hj,e⟩ := h
  unfold shared
  apply decide_eq_true
  rw [first,first,← e,(l.same 0 j hj).2]

variable {a b : Layout}

private theorem leSlot (e : code a = code b) (i : Row) :
    (b.slot i).val ≤ (a.slot i).val := by
  have h := walk a i (a.slot i).val
  rw [Nat.sub_self,← first,e,walk,first] at h
  have eq := congrArg (fun x => (b.slot x).val) h
  rw [b.atSlot i _ (lt_of_le_of_lt (Nat.sub_le _ _) (b.lt i)),
    b.atSlot i _ (WhirHonestLayout.zero b i)] at eq
  omega

theorem slots (e : code a = code b) : a.slot = b.slot := by
  funext i
  exact Fin.ext (le_antisymm (leSlot e.symm i) (leSlot e i))

private theorem includeRow (e : code a = code b) (i : Row) (j : ℕ)
    (h : j < (a.width i).val) : j < (b.width i).val ∧ a.order i j = b.order i j := by
  let x := a.order i j
  have loc : (b.slot x).val = j := by rw [← slots e]; exact a.atSlot i j h
  have start : b.order x 0 = b.order i 0 := by
    rw [← first,← first,← e,first,first]
    exact congrFun (a.same i j h).2 0
  have hx := b.same x 0 (WhirHonestLayout.zero b x)
  rw [start,(b.same i 0 (WhirHonestLayout.zero b i)).1,
    (b.same i 0 (WhirHonestLayout.zero b i)).2] at hx
  change j < (b.width i).val ∧ x = b.order i j
  rw [← loc,hx.1,hx.2]
  exact ⟨b.lt x,(b.self x).symm⟩

theorem widths (e : code a = code b) : a.width = b.width := by
  funext i
  apply Fin.ext
  exact le_antisymm (le_of_not_gt fun h => (lt_irrefl _ (includeRow e i _ h).1))
    (le_of_not_gt fun h => (lt_irrefl _ (includeRow e.symm i _ h).1))

theorem orders (e : code a = code b) (i : Row) (j : ℕ) (h : j < (a.width i).val) :
    a.order i j = b.order i j := (includeRow e i j h).2

end
end FormalProof4FHE.HasteBoots.WhirHonestLayoutCodes
