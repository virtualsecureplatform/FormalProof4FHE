module
public import FormalProof4FHE.HasteBoots.HayatePaths
public import FormalProof4FHE.HasteBoots.HayatePositions

@[expose] public section
/-!
# Identifying requests by stream and local position

A role alternates between parent, lookup child, parent and opening
child. Count only effective draws inside a stream. When the parent
resumes, its counter continues. Children can restart from zero
because their stream labels distinguish them. Across the two roles
the parent ranges are disjoint and a child position can recur once.
-/
namespace FormalProof4FHE.HasteBoots.HayateIndex

open HayateOrder (Transcript)
open HayateProfiles (Tape)
open HayateAddress (Leaf)
open HayateRole (calls)
open HayatePositions (Slot first second)
open Quantum
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000

inductive Group where
  | parent | lookup | opening
  deriving DecidableEq

structure Layout (n : ℕ) where
  offset : ℕ
  early : ℕ
  lookup : ℕ
  late : ℕ
  opening : ℕ
  size : n = early + lookup + late + opening

variable {n m : ℕ}

namespace Layout
variable (a : Layout n) (b : Layout m)

def position (i : Fin n) : Group × ℕ :=
  if i.val < a.early then (.parent,a.offset+i.val)
  else if i.val < a.early+a.lookup then (.lookup,i.val-a.early)
  else if i.val < a.early+a.lookup+a.late then (.parent,a.offset+i.val-a.lookup)
  else (.opening,i.val-(a.early+a.lookup+a.late))

theorem injective : Function.Injective a.position := by
  intro i j eq
  apply Fin.ext
  unfold position at eq
  split_ifs at eq <;> simp at eq <;> omega

theorem range (i : Fin n) (p : (a.position i).1 = .parent) :
    a.offset ≤ (a.position i).2 ∧ (a.position i).2 < a.offset+a.early+a.late := by
  unfold position at *
  split_ifs at * <;> simp at * <;> omega

theorem child (after : a.offset+a.early+a.late ≤ b.offset)
    (i : Fin n) (j : Fin m) (eq : a.position i = b.position j) :
    (b.position j).1 ≠ .parent := by
  intro h
  have p := a.range i (by rwa [eq])
  have r := b.range j h
  rw [eq] at p
  omega

end Layout

variable {j d h : ℕ} {bs xs ys : List Bool}

def role (off j n d : ℕ) (bs xs ys : List Bool) :
    Layout (calls j n d bs xs ys).length where
  offset := off
  early := xs.length
  lookup := (HayateGkr.calls j n).length
  late := ys.length
  opening := (HayateStage.calls d bs).length
  size := by simp only [calls,List.length_append]; omega

theorem lookup {off : ℕ} (a : Fin (j+1)) :
    (role off j n d bs xs ys).position (first a) = (.lookup,2*a.val) ∧
    (role off j n d bs xs ys).position (second a) = (.lookup,2*a.val+1) := by
  simp only [role,Layout.position,first,second,HayateGkr.calls,List.length_append,
    List.length_replicate]
  split_ifs <;> simp <;> omega

variable {D : Type} {W : QReg → Type} {ms ks : List Bool}

/-- Reading a public coordinate is enough. Equality of inputs does
    not have to identify the entire proof. -/
structure Located (t : Transcript D W ms) (layout : Layout ms.length)
    (index : D → Group × ℕ) : Prop where
  tagged : ∀ i z, t.tag z = some i → index z = layout.position i

namespace Located
variable {t : Transcript D W ms} {u : Transcript D W ks}
    {a : Layout ms.length} {b : Layout ks.length} {index : D → Group × ℕ}
    (main : Located t a index) (key : Located u b index)

include main

theorem atQuery (i : Fin ms.length) (f : D → Tape) (l : Leaf W) :
    index (t.query i f l) = a.position i := main.tagged i _ (t.tagged i f l _)

include key

theorem once (f : D → Tape) (l : Leaf W) : HayatePaths.one t u f l := by
  intro i j k hj hk
  have ej := (main.atQuery j f l).symm.trans (key.tagged _ _ hj)
  have ek := (main.atQuery k f l).symm.trans (key.tagged _ _ hk)
  rw [a.injective (ej.trans ek.symm)]

theorem overlap (after : a.offset+a.early+a.late ≤ b.offset)
    (f : D → Tape) (l : Leaf W) (i : Fin ks.length) (j : Fin ms.length)
    (eq : u.query i f l = t.query j f l) :
    (a.position j).1 = (b.position i).1 ∧ (b.position i).1 ≠ .parent := by
  have e := (main.atQuery j f l).symm.trans ((congrArg index eq.symm).trans (key.atQuery i f l))
  exact ⟨congrArg Prod.fst e,a.child b after j i e⟩

end Located

end
end FormalProof4FHE.HasteBoots.HayateIndex
