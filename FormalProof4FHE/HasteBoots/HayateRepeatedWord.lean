module
public import FormalProof4FHE.HasteBoots.HayateInitial

@[expose] public section
/-!
# Equal commitments and the received word

A repeated descriptor with a non-singleton tree would reuse a slot
and fail the group check. Two singleton descriptors may coincide.
When their table heights and local row indices agree they select the
same frozen word. The comparison also works at different observation
times, by transport to the common final cache.
-/
namespace FormalProof4FHE.HasteBoots.HayateRepeatedWord

open WhirTableSlots (Tables Valid count own at_slot)
open WhirTableRows (height group localRow globalRow)
open WhirMultiProof (Cache)
open HayateTables (Layout)
open HayateInitial (Source)
open HayateLeaves (Tree)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

variable {n cap b r : ℕ} {lift : Bool}

section Slots
variable (a : Tables n) (ok : Valid a cap) {i j : Fin n}

include ok in
theorem single (ne : i ≠ j) (eq : a.desc i = a.desc j) : count a i = 1 := by
  by_contra other
  apply ne
  apply ok.distinct
  · have h : count a j ≠ 1 := by rwa [count,← eq]
    rw [WhirTableSlots.key,WhirTableSlots.key,ite_eq_right other,ite_eq_right h,eq]
  rw [WhirTableSlots.slot,WhirTableSlots.slot,eq]

theorem index (h : count a i = 1) : (own a ok i).val = 0 := by
  have t := (own a ok i).isLt
  omega

theorem arity (h : count a i = 1) : (group a ok i).rows = a.rows i := by
  change ∑ k, height a ok i k = _
  rw [Finset.sum_eq_single (own a ok i),height,at_slot]
  · intro k _ ne
    have := index a ok h
    exact absurd (Fin.ext (show k.val = (own a ok i).val by omega)) ne
  simp

theorem position (h : count a i = 1) (k : Fin (a.rows i)) :
    (localRow a ok i k).val = k.val := by
  rw [WhirTableRows.local_offset]
  suffices WhirTableRows.offset (height a ok i) (own a ok i) = 0 by rw [this,zero_add]
  refine Finset.sum_eq_zero ?_
  intro z _
  exact (Nat.not_lt_zero _ (z.isLt.trans_eq (index a ok h))).elim

end Slots

theorem cell {a c : Tree} {m n : ℕ} {j : Fin m} {k : Fin n}
    (tree : a = c) (height : m = n) (pos : j.val = k.val)
    (l : Bool) (ctx : NativeRootMessage.Digest) (b x : ℕ) :
    a.data (HayateBlocks.base l ctx m) b x j = c.data (HayateBlocks.base l ctx n) b x k := by
  subst c n
  obtain rfl := Fin.ext pos
  rfl

def decode (p : Layout n) (b x : ℕ) (row : HayateBlocks.Row) :=
  HayateBase.up (WhirMultiProof.baseValue
    (row.tree.data (HayateBlocks.base p.lift p.ctx row.arity) b x row.slot))

theorem frozen (p : Layout n) (old : Fin n → Cache) (b : ℕ) {i j : Fin n}
    (time : old i = old j) (eq : p.commit i = p.commit j) (sizes : p.rows i = p.rows j)
    (s : Fin (p.rows i)) (t : Fin (p.rows j)) (pos : s.val = t.val) :
    p.frozen old b (globalRow (p.bind (p.tags old)) i s) =
      p.frozen old b (globalRow (p.bind (p.tags old)) j t) := by
  by_cases same : i = j
  · subst j
    obtain rfl := Fin.ext pos
    rfl
  rw [Layout.frozen]
  split
  · next ok =>
    let a := p.bind (p.tags old)
    have e : a.desc i = a.desc j := by
      change p.tags old i = p.tags old j
      simp only [Layout.tags,time,eq]
    have hi := single a ok same e
    have hj := single a ok (Ne.symm same) e.symm
    have h : (group a ok i).rows = (group a ok j).rows :=
      (arity a ok hi).trans (sizes.trans (arity a ok hj).symm)
    have ht : Tree.mk (old i) (a.desc i).tree = Tree.mk (old j) (a.desc j).tree := by
      rw [time,e]
    funext x
    change decode p b x.val (p.flatten _ ok 0 (fun _ => []) old (globalRow a i s)) =
      decode p b x.val (p.flatten _ ok 0 (fun _ => []) old (globalRow a j t))
    rw [Layout.address,Layout.address]
    exact congrArg (fun z => HayateBase.up (WhirMultiProof.baseValue z))
      (cell ht h ((position a ok hi s).trans (pos.trans (position a ok hj t).symm)) p.lift p.ctx b x.val)
  rfl

abbrev Label := NativeRootMessage.Digest × ℕ × ℕ

def label (a : Layout n) (i : Fin a.size) : Label :=
  let t := a.unpackRow i
  (a.commit t.1,a.rows t.1,t.2.val)

theorem at_row (a : Layout n) (i : Fin n) (j : Fin (a.rows i)) :
    label a (finSigmaFinEquiv (n := a.rows) ⟨i,j⟩) = (a.commit i,a.rows i,j.val) := by
  exact congrArg (fun t : Σ i, Fin (a.rows i) => (a.commit t.1,a.rows t.1,t.2.val))
    (WhirLookupLayout.unpack a.rows ⟨i,j⟩)

theorem identical (a : Layout n) (db : Cache) (b : ℕ) (i j : Fin a.size)
    (same : label a i = label a j) :
    a.frozen (fun _ => db) b i = a.frozen (fun _ => db) b j := by
  obtain ⟨⟨x,s⟩,rfl⟩ := (finSigmaFinEquiv (n := a.rows)).surjective i
  obtain ⟨⟨y,t⟩,rfl⟩ := (finSigmaFinEquiv (n := a.rows)).surjective j
  rw [at_row,at_row] at same
  obtain ⟨eq,sz,pos⟩ := (show a.commit x = a.commit y ∧ a.rows x = a.rows y ∧ s.val = t.val
    by simpa only [Prod.mk.injEq] using same)
  exact frozen a (fun _ => db) b (i := x) (j := y) rfl eq sz s t pos

def tag (s : Source lift b r) (i : Fin r) := label s.layout (i.cast s.size.symm)

theorem final (s : Source lift b r) (db : Cache) (i j : Fin r) (eq : tag s i = tag s j) :
    ({ s with old := fun _ => db } : Source lift b r).rows i =
      ({ s with old := fun _ => db } : Source lift b r).rows j :=
  identical s.layout db b _ _ eq

theorem stable (s : Source lift b r) (db : Cache) (safe : ¬ s.loss db)
    (le : ∀ i, WhirCacheAgreement.Extends (s.old i) db)
    (i j : Fin r) (eq : tag s i = tag s j) : s.rows i = s.rows j := by
  rw [s.stable db safe le]
  exact final s db i j eq

end
end FormalProof4FHE.HasteBoots.HayateRepeatedWord
