module
public import FormalProof4FHE.HasteBoots.WhirFinishedAudit

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirTableSlots
open NativeRootMessage (Digest)
open WhirMultiProof (Descriptor)
open WhirLiftCache (Groups Group)
open scoped Classical
noncomputable section

/-- The table index is the order used by the row claims. A descriptor
contains the raw tree root, slot and count from the proof. -/
structure Tables (n : ℕ) where
  ctx : Digest
  rows : Fin n → ℕ
  commit : Fin n → Digest
  desc : Fin n → Descriptor

variable {n : ℕ} (a : Tables n)

abbrev Key (n : ℕ) := Fin n ⊕ Digest

def count (i : Fin n) := (a.desc i).count.val
def slot (i : Fin n) := (a.desc i).slot.val

/-- Rust allocates a fresh singleton even when another table has the
same tree. Larger groups merge by tree and must agree on their size. -/
def key (i : Fin n) : Key n :=
  if count a i = 1 then .inl i else .inr (a.desc i).tree

def order := ((List.ofFn (key a)).reverse.dedup).reverse

def index (i : Fin n) := (order a).idxOf (key a i)

theorem present (i : Fin n) : key a i ∈ order a := by
  simp [order,List.mem_ofFn]

theorem lt (i : Fin n) : index a i < (order a).length :=
  List.idxOf_lt_length_of_mem (present a i)

theorem shared (i j : Fin n) : index a i = index a j ↔ key a i = key a j := by
  constructor
  · intro h
    have e := congrArg (fun k => (order a)[k]?) h
    simpa only [index,List.getElem?_idxOf (present a i),List.getElem?_idxOf (present a j),
      Option.some.injEq] using e
  · intro h
    rw [index,index,h]

def members (i : Fin n) := Finset.univ.filter fun j => key a j = key a i

/-- Check physical row bounds, equal declared counts, distinct slots and
the number of members. No vector of the declared size is needed. -/
structure Valid (cap : ℕ) : Prop where
  nonempty : 0 < n
  sizes : ∀ i, 0 < a.rows i ∧ a.rows i ≤ cap
  range : ∀ i, slot a i < count a i
  agree : ∀ i j, key a i = key a j → count a i = count a j
  distinct : ∀ i j, key a i = key a j → slot a i = slot a j → i = j
  full : ∀ i, (members a i).card = count a i

variable {cap : ℕ} (ok : Valid a cap)

include ok in
theorem complete (i : Fin n) : (members a i).image (slot a) = Finset.range (count a i) := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_range.mpr ((ok.range j).trans_eq (ok.agree j i (Finset.mem_filter.mp hj).2))
  · rw [Finset.card_range,Finset.card_image_of_injOn,ok.full]
    intro j hj k hk
    exact ok.distinct j k ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hk).2.symm)

include ok in
theorem found (i : Fin n) (s : Fin (count a i)) :
    ∃ j, key a j = key a i ∧ slot a j = s.val := by
  have h := Finset.mem_range.mpr s.isLt
  rw [← complete a ok i] at h
  obtain ⟨j,hj,e⟩ := Finset.mem_image.mp h
  exact ⟨j,(Finset.mem_filter.mp hj).2,e⟩

def table (i : Fin n) (s : Fin (count a i)) := (found a ok i s).choose

theorem member (i : Fin n) (s : Fin (count a i)) :
    key a (table a ok i s) = key a i ∧ slot a (table a ok i s) = s.val :=
  (found a ok i s).choose_spec

def own (i : Fin n) : Fin (count a i) := ⟨slot a i,ok.range i⟩

theorem at_slot (i : Fin n) : table a ok i (own a ok i) = i :=
  ok.distinct _ _ (member a ok i _).1 (member a ok i _).2

theorem same_tree {i j : Fin n} (h : key a i = key a j) :
    (a.desc i).tree = (a.desc j).tree := by
  unfold key at h
  split_ifs at h <;> simp_all

include ok in
theorem slot_limit (i : Fin n) : count a i ≤ n := by
  rw [← ok.full]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

include ok in
/-- The slot vectors for any prefix of distinct groups fit together in n
slots. Representatives can be in any order, including first appearance. -/
theorem allocated (reps : Finset (Fin n)) (unique : Set.InjOn (key a) reps) :
    ∑ i ∈ reps, count a i ≤ n := by
  have disj : (reps : Set (Fin n)).PairwiseDisjoint (members a) := by
    intro i hi j hj ne
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    exact ne (unique hi hj ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2))
  simp only [← ok.full]
  rw [← Finset.card_biUnion disj]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

include ok in
theorem reserve (reps : Finset (Fin n)) (unique : Set.InjOn (key a) reps)
    (i : Fin n) (fresh : ∀ j ∈ reps, key a i ≠ key a j) :
    count a i ≤ n - ∑ j ∈ reps, count a j := by
  have hi : i ∉ reps := fun h => fresh i h rfl
  have inj : Set.InjOn (key a) (↑(insert i reps) : Set (Fin n)) := by
    intro x mx y my eq
    rcases Finset.mem_insert.mp mx with rfl|hx <;> rcases Finset.mem_insert.mp my with rfl|hy
    · rfl
    · exact (fresh _ hy eq).elim
    · exact (fresh _ hx eq.symm).elim
    · exact unique hx hy eq
  have h := allocated a ok _ inj
  rw [Finset.sum_insert hi] at h
  omega

include ok in
theorem exhausted (reps : Finset (Fin n)) (unique : Set.InjOn (key a) reps)
    (all : ∀ i, ∃ j ∈ reps, key a i = key a j) :
    ∑ i ∈ reps, count a i = n := by
  have cover : reps.biUnion (members a) = Finset.univ := by
    refine Finset.eq_univ_of_forall ?_
    intro i
    obtain ⟨j,hj,eq⟩ := all i
    exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩⟩
  apply le_antisymm (allocated a ok _ unique)
  have h := Finset.card_biUnion_le (s := reps) (t := members a)
  simpa only [cover,Finset.card_univ,Fintype.card_fin,ok.full] using h

end
end FormalProof4FHE.HasteBoots.WhirTableSlots
