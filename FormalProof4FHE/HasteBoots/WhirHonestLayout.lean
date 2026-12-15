module
public import FormalProof4FHE.HasteBoots.WhirHonestSlots

@[expose] public section
/-! Compute the descriptor trees directly from ordered groups before
the verifier constructs its table. Standalone rows keep distinct keys. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestLayout
open InputIndexedOracle
open NativeRootMessage (Digest)
open WhirGroupSlots (Row Info Blocks key Accepted)
open WhirHonestSlots (Fits accepted necessary)
open WhirMultiProof (plain)
noncomputable section

structure Layout where
  width : Row → Fin (2^32)
  slot : Row → Fin (2^32)
  order : Row → ℕ → Row
  lt : ∀ i, (slot i).val < (width i).val
  self : ∀ i, order i (slot i).val = i
  atSlot : ∀ i j, j < (width i).val → (slot (order i j)).val = j
  same : ∀ i j, j < (width i).val →
    width (order i j) = width i ∧ order (order i j) = order i

def standalone : Layout where
  width _ := 1
  slot _ := 0
  order i _ := i
  lt _ := by decide
  self _ := rfl
  atSlot := by intro i j h; change j < 1 at h; change 0 = j; omega
  same _ _ _ := ⟨rfl,rfl⟩

variable (l : Layout) (w : World) (ctx : Digest) (rows : Blocks)

def hash (width : ℕ) (order : ℕ → Row) :=
  WhirHonestTree.root w (fun i => plain ctx i)
    (fun i (j : Fin width) => rows (order j.val) i) 15

def tree (i : Row) := hash w ctx rows (l.width i).val (l.order i)

def info : Info := fun i => ⟨tree l w ctx rows i,l.slot i,l.width i⟩

def Distinct := ∀ i j, (l.width i).val ≠ 1 → (l.width j).val ≠ 1 →
  tree l w ctx rows i = tree l w ctx rows j → l.order i 0 = l.order j 0

theorem singles : Distinct standalone w ctx rows := by
  intro i j hi
  exact (hi rfl).elim

theorem zero (i : Row) : 0 < (l.width i).val := Nat.zero_lt_of_lt (l.lt i)

theorem key_eq (i : Row) : key (info l w ctx rows) i =
    if (l.width i).val = 1 then Sum.inl i else Sum.inr (tree l w ctx rows i) := rfl

theorem member (i : Row) (j : ℕ) (lt : j < (l.width i).val) :
    key (info l w ctx rows) (l.order i j) = key (info l w ctx rows) i := by
  obtain ⟨width,order⟩ := l.same i j lt
  simp only [key_eq,tree,width,order]
  by_cases one : (l.width i).val = 1
  · simp only [one,ite_true]
    have slot := l.lt i
    rw [show j = (l.slot i).val by omega,l.self]
  · simp [one]

theorem agree (good : Distinct l w ctx rows) (i j : Row)
    (eq : key (info l w ctx rows) i = key (info l w ctx rows) j) :
    l.width i = l.width j ∧ l.order i = l.order j := by
  simp only [key_eq] at eq
  by_cases a : (l.width i).val = 1 <;> by_cases b : (l.width j).val = 1 <;>
    simp only [a,b,ite_true,ite_false] at eq
  · cases Sum.inl.inj eq
    exact ⟨rfl,rfl⟩
  · contradiction
  · contradiction
  ·
    have same := good i j a b (Sum.inr.inj eq)
    obtain ⟨wi,oi⟩ := l.same i 0 (zero l i)
    obtain ⟨wj,oj⟩ := l.same j 0 (zero l j)
    rw [same] at wi oi
    exact ⟨wi.symm.trans wj,oi.symm.trans oj⟩

theorem filled :
    (∃ t, Accepted (info l w ctx rows) t) ↔ Distinct l w ctx rows := by
  constructor
  · rintro ⟨t,ok⟩ i j hi hj eq
    have h := necessary _ ok
    apply h.unique
    · rw [member l w ctx rows i 0 (zero l i),member l w ctx rows j 0 (zero l j)]
      simp only [key_eq,ite_eq_right hi,ite_eq_right hj,eq]
    · exact (l.atSlot i 0 (zero l i)).trans (l.atSlot j 0 (zero l j)).symm
  · intro good
    apply accepted
    refine ⟨l.lt,?_,?_,?_⟩
    · intro i j eq
      exact congrArg Fin.val (agree l w ctx rows good i j eq).1
    · intro i j eq slot
      change (l.slot i).val = (l.slot j).val at slot
      exact (l.self i).symm.trans (by rw [(agree l w ctx rows good i j eq).2,slot,l.self])
    · intro i j lt
      exact ⟨l.order i j,member l w ctx rows i j lt,l.atSlot i j lt⟩

theorem one_group (h : ∀ i j, (l.width i).val ≠ 1 → (l.width j).val ≠ 1 →
    l.order i 0 = l.order j 0) : Distinct l w ctx rows :=
  fun i j a b _ => h i j a b

def together : Layout where
  width _ := 4
  slot i := ⟨i.val,by omega⟩
  order _ j := ⟨j%4,by omega⟩
  lt i := i.isLt
  self i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  atSlot _ _ h := Nat.mod_eq_of_lt h
  same _ _ _ := ⟨rfl,rfl⟩

theorem joint : Distinct together w ctx rows :=
  one_group together w ctx rows (fun _ _ _ _ => rfl)

end
end FormalProof4FHE.HasteBoots.WhirHonestLayout
