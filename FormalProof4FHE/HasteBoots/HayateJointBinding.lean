module
public import FormalProof4FHE.HasteBoots.HayateJointGroups

@[expose] public section
/-! The projected tree and slot domains are different from WHIR's bound
roots. Recover the raw tree, context, full vector of row counts and slot
from one logged commitment. No equality of table sizes is assumed. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire
open NativeRootMessage (Digest)
open WhirMultiProof (Raw raw raw_len raw_inj)
open TranscriptFrame (littleEndian littleEndian_length fromLittleEndian
  fromLittleEndian_littleEndian)
open NativeTranscript (utf8)
open WhirTableSlots (Tables)

structure Shape where
  context : Digest
  tree : Digest
  counts : List Raw

def groupInput (x : Shape) : Bytes :=
  utf8 "hayate/prs/tree/v1" ++ List.ofFn x.context ++ List.ofFn x.tree ++
    littleEndian 8 x.counts.length ++ x.counts.flatMap raw

def slotInput (bound : Digest) (slot : Fin (2^32)) : Bytes :=
  utf8 "hayate/prs/slot/v1" ++ List.ofFn bound ++ littleEndian 4 slot.val

theorem packed_inj : Function.Injective (List.flatMap raw) := by
  intro xs ys eq
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => have := congrArg List.length eq; simp [raw_len] at this; omega
  | cons x xs ih =>
    cases ys with
    | nil => have := congrArg List.length eq; simp [raw_len] at this
    | cons y ys =>
      obtain ⟨h,t⟩ := List.append_inj eq ((raw_len x).trans (raw_len y).symm)
      rw [raw_inj h,ih t]

theorem group_inj : Function.Injective groupInput := by
  rintro ⟨c,t,x⟩ ⟨d,u,y⟩ eq
  unfold groupInput at eq
  obtain ⟨h,words⟩ := List.append_inj eq (by simp [littleEndian_length])
  obtain ⟨h,_⟩ := List.append_inj h (by simp)
  obtain ⟨h,tree⟩ := List.append_inj h (by simp)
  have h1 : c = d := List.ofFn_injective (List.append_cancel_left h)
  have h2 : t = u := List.ofFn_injective tree
  have h3 : x = y := packed_inj words
  rw [h1,h2,h3]

theorem slot_inj {x y : Digest} {i j : Fin (2^32)}
    (eq : slotInput x i = slotInput y j) : x = y ∧ i = j := by
  obtain ⟨h,k⟩ := List.append_inj eq (by simp)
  have le := congrArg fromLittleEndian k
  rw [fromLittleEndian_littleEndian _ _ i.isLt,fromLittleEndian_littleEndian _ _ j.isLt] at le
  exact ⟨List.ofFn_injective (List.append_cancel_left h),Fin.ext le⟩

structure Bound (b : Registry) (commit : Digest) (x : Shape) (slot : Fin (2^32)) : Prop where
  group : b.has (groupInput x)
  slotSeen : b.has (slotInput (b.hash (groupInput x)) slot)
  value : b.hash (slotInput (b.hash (groupInput x)) slot) = commit

theorem Bound.unique {b : Registry} {commit : Digest} {x y : Shape} {i j : Fin (2^32)}
    (hx : Bound b commit x i) (hy : Bound b commit y j) : x = y ∧ i = j := by
  obtain ⟨same,slot⟩ := slot_inj
    (b.inject hx.slotSeen hy.slotSeen (hx.value.trans hy.value.symm))
  exact ⟨group_inj (b.inject hx.group hy.group same),slot⟩

def location (b : Registry) (commit : Digest) : Option (Shape × Fin (2^32)) :=
  if h : ∃ p : Shape × Fin (2^32), Bound b commit p.1 p.2 then some h.choose else none

theorem Bound.resolve {b : Registry} {commit : Digest} {x : Shape} {i : Fin (2^32)}
    (h : Bound b commit x i) : location b commit = some (x,i) := by
  have ex : ∃ p : Shape × Fin (2^32), Bound b commit p.1 p.2 := ⟨(x,i),h⟩
  rw [location,dite_eq_left ex]
  exact congrArg some (Prod.ext (ex.choose_spec.unique h).1 (ex.choose_spec.unique h).2)

namespace Directory
variable {t cap : ℕ} (a : Tables t) (ok : WhirTableSlots.Valid a cap) (fits : cap < 2^64)

def counts (g : Group a) : List Raw :=
  List.ofFn fun s => ⟨height a ok g s,(ok.sizes _).2.trans_lt fits⟩

def shape (g : Group a) : Shape := ⟨a.ctx,(layout a ok).root g,counts a ok fits g⟩

def resolved (b : Registry) : Prop :=
  ∀ g s, let j := owner a ok ⟨g,s⟩
         Bound b (a.commit j) (shape a ok fits g) (a.desc j).slot

theorem bound_table {b : Registry} (h : resolved a ok fits b) (j : Fin t) :
    location b (a.commit j) = some (shape a ok fits (group a j),(a.desc j).slot) := by
  obtain ⟨⟨g,s⟩,rfl⟩ := owner_bijective a ok |>.surjective j
  rw [owner_group]
  exact (h g s).resolve

theorem count_at (s : Slot a) :
    (counts a ok fits s.1)[WhirTableSlots.slot a (owner a ok s)]? =
      some (⟨a.rows (owner a ok s),(ok.sizes _).2.trans_lt fits⟩ : Raw) := by
  rw [owner_slot,counts,List.getElem?_eq_getElem (by simp),List.getElem_ofFn]
  rfl

end Directory

namespace Directory

variable {t cap : ℕ} {a : Tables t} {ok : WhirTableSlots.Valid a cap}
    {fits : cap < 2^64} {b : Registry}

def describes (x : Shape) (k : Fin (2^32)) (ctx : Digest) (d : WhirMultiProof.Descriptor)
    (rows : ℕ) : Prop :=
  x.context = ctx ∧ x.tree = d.tree ∧ k = d.slot ∧ x.counts.length = d.count.val ∧
    (x.counts[k.val]?).map Fin.val = some rows

theorem describes.inject {x : Shape} {k : Fin (2^32)} {c e : Digest}
    {d f : WhirMultiProof.Descriptor} {u v : ℕ}
    (h : describes x k c d u) (g : describes x k e f v) : c = e ∧ d = f ∧ u = v := by
  obtain ⟨hc,ht,hs,hn,he⟩ := h
  obtain ⟨gc,gt,gs,gn,ge⟩ := g
  have tree := ht.symm.trans gt
  have slot := hs.symm.trans gs
  have len := Fin.ext (hn.symm.trans gn)
  refine ⟨hc.symm.trans gc,?_,Option.some.inj (he.symm.trans ge)⟩
  cases d; cases f; congr

theorem details (h : resolved a ok fits b) (j : Fin t) :
    ∃ x k, location b (a.commit j) = some (x,k) ∧ describes x k a.ctx (a.desc j) (a.rows j) := by
  obtain ⟨s,rfl⟩ := (owner_bijective a ok).surjective j
  refine ⟨_,_,bound_table _ _ _ h _,?_⟩
  rw [owner_group]
  refine ⟨rfl,(owner_tree a ok s).symm,rfl,?_,?_⟩
  · rw [shape,counts,List.length_ofFn]
    exact ok.agree _ _ (WhirTableSlots.member a ok _ s.2).1.symm
  · change ((counts a ok fits s.1)[WhirTableSlots.slot a (owner a ok s)]?).map Fin.val = _
    rw [count_at]
    rfl

/-- Roots are supplied to BatchFold before the point is sampled. Even
a directory disclosed afterwards has at most one interpretation. -/
theorem unique {t' : Tables t} {cap' : ℕ} {ok' : WhirTableSlots.Valid t' cap'}
    {fits' : cap' < 2^64} (h : resolved a ok fits b) (h' : resolved t' ok' fits' b)
    (roots : a.commit = t'.commit) : a = t' := by
  have same (j : Fin t) : a.ctx = t'.ctx ∧ a.desc j = t'.desc j ∧ a.rows j = t'.rows j := by
    obtain ⟨x,k,hx,dx⟩ := details h j
    obtain ⟨y,l,hy,dy⟩ := details h' j
    rw [roots] at hx
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hx.symm.trans hy))
    exact dx.inject dy
  have ctx := (same ⟨0,ok.nonempty⟩).1
  have desc := funext fun j => (same j).2.1
  have rows := funext fun j => (same j).2.2
  cases a; cases t'; congr

end Directory

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
