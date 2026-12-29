module
public import FormalProof4FHE.HasteBoots.WhirTableSlots

@[expose] public section
namespace FormalProof4FHE.HasteBoots.HayateRustGroups
open NativeRootMessage (Digest)
open WhirTableSlots
open scoped Classical
noncomputable section

abbrev Group := Digest × List ℕ
abbrev Packed := List Group

/-- One successful call to the allocation and insertion helper. Empty cells
are marked by the table count, outside the range of table indices. -/
inductive Step (n t : ℕ) (root : Digest) (size pos left : ℕ) (gs : Packed) :
    ℕ → Packed → Prop where
  | fresh (next : ℕ) (hr : pos < size)
      (empty : ∀ g ∈ gs, 1 < size → 1 < g.2.length → g.1 ≠ root)
      (budget : next + size = left) :
      Step n t root size pos left gs next
        (gs ++ [(root, (List.replicate size n).set pos t)])
  | reuse (k : ℕ) (g : Group) (atK : gs[k]? = some g)
      (eq : g.1 = root) (large : 1 < g.2.length)
      (shape : g.2.length = size) (cell : g.2[pos]? = some n) :
      Step n t root size pos left gs left (gs.set k (g.1, g.2.set pos t))

variable {n : ℕ} (a : Tables n)

def seen (t : ℕ) := (((List.ofFn (key a)).take t).reverse.dedup).reverse

def cost (gs : Packed) := (gs.map fun g => g.2.length).sum

theorem seen_unique (t : ℕ) : (seen a t).Nodup := by
  simp [seen,List.nodup_dedup]

theorem seen_early {t k : ℕ} {x : Key n} (h : (seen a t)[k]? = some x) :
    ∃ i : Fin n, i.val < t ∧ key a i = x := by
  have hx := List.mem_iff_getElem?.mpr ⟨k,h⟩
  simp only [seen,List.mem_reverse,List.mem_dedup] at hx
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hx
  obtain ⟨hj,eq⟩ := List.getElem?_eq_some_iff.mp hj
  simp only [List.length_take,List.length_ofFn,lt_min_iff] at hj
  refine ⟨⟨j,hj.2⟩,hj.1,?_⟩
  simpa only [List.getElem_take,List.getElem_ofFn] using eq

theorem seen_step (i : Fin n) :
    seen a (i.val + 1) = if key a i ∈ seen a i.val then seen a i.val
      else seen a i.val ++ [key a i] := by
  have h : i.val < (List.ofFn (key a)).length := by simp
  unfold seen
  rw [List.take_succ_eq_append_getElem h]
  simp only [List.getElem_ofFn,List.reverse_append,List.reverse_singleton,List.singleton_append,
    List.dedup_cons,List.mem_reverse,List.mem_dedup]
  split <;> simp

theorem locate {xs : List (Key n)} (nd : xs.Nodup) {k : ℕ} {x : Key n}
    (h : xs[k]? = some x) : xs.idxOf x = k := by
  obtain ⟨b,rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact nd.idxOf_getElem _ b

structure Prefix (t left : ℕ) (gs : Packed) : Prop where
  len : gs.length = (seen a t).length
  spent : cost gs + left = n
  placed : ∀ j : Fin n, j.val < t →
    ∃ (k : ℕ) (g : Group), (seen a t)[k]? = some (key a j) ∧ gs[k]? = some g ∧
      g.1 = (a.desc j).tree ∧ g.2.length = count a j ∧ g.2[slot a j]? = some j.val

theorem empty : Prefix a 0 n [] := by
  exact ⟨by simp [seen],by simp [cost],fun j h => by omega⟩

variable {a} {gs : Packed} {t left : ℕ}

theorem Prefix.atGroup (p : Prefix a t left gs) {k : ℕ} {g : Group}
    (atK : gs[k]? = some g) :
    ∃ j : Fin n, (seen a t)[k]? = some (key a j) ∧
      g.1 = (a.desc j).tree ∧ g.2.length = count a j := by
  have hk := (List.getElem?_eq_some_iff.mp atK).choose
  rw [p.len] at hk
  have hs := List.getElem?_eq_getElem hk
  obtain ⟨j,hj,hx⟩ := seen_early a hs
  rw [← hx] at hs
  obtain ⟨k',g',hk',hg',eq,shape,_⟩ := p.placed j hj
  have kk := (locate (seen_unique a t) hk').symm.trans (locate (seen_unique a t) hs)
  subst k'
  have gg := Option.some.inj (hg'.symm.trans atK)
  subst g'
  exact ⟨j,hs,eq,shape⟩
theorem Prefix.newKey {i : Fin n} (p : Prefix a i.val left gs)
    (hr : slot a i < count a i)
    (fresh : ∀ g ∈ gs, 1 < count a i → 1 < g.2.length → g.1 ≠ (a.desc i).tree) :
    key a i ∉ seen a i.val := by
  intro mem
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨j,hj,hkey⟩ := seen_early a hk
  obtain ⟨l,g,_,hg,tree,shape,hcell⟩ := p.placed j hj
  have ne : j ≠ i := fun h => (Nat.ne_of_lt hj) (congrArg Fin.val h)
  unfold key at hkey
  split_ifs at hkey with js si
  · exact ne (Sum.inl.inj hkey)
  have big : 1 < count a i := by omega
  have len : 1 < g.2.length := by
    have := (List.getElem?_eq_some_iff.mp hcell).choose
    omega
  exact fresh g (List.mem_iff_getElem?.mpr ⟨l,hg⟩) big len (tree.trans (Sum.inr.inj hkey))

theorem Prefix.allocate {i : Fin n} (p : Prefix a i.val left gs) (next : ℕ)
    (hr : slot a i < count a i) (fresh : key a i ∉ seen a i.val)
    (budget : next + count a i = left) :
    Prefix a (i.val + 1) next
      (gs ++ [((a.desc i).tree, (List.replicate (count a i) n).set (slot a i) i.val)]) := by
  have hs := seen_step a i
  rw [ite_eq_right fresh] at hs
  refine ⟨by simp [hs,p.len],?_,?_⟩
  · simp only [cost,List.map_append,List.map_singleton,List.length_set,
      List.length_replicate,List.sum_append,List.sum_singleton]
    have h := p.spent
    unfold cost at h
    omega
  intro j hj
  rw [hs]
  by_cases eq : j = i
  · subst j
    refine ⟨gs.length,((a.desc i).tree, (List.replicate (count a i) n).set (slot a i) i.val),
      ?_,?_,rfl,?_,?_⟩
    · rw [List.getElem?_append_right (le_of_eq p.len.symm),p.len]
      simp
    · simp
    · simp
    · simp [hr]
  · have lt : j.val < i.val := by omega
    obtain ⟨k,g,hk,hg,rest⟩ := p.placed j lt
    refine ⟨k,g,?_,?_,rest⟩
    · rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).choose]
    · rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hg).choose]
theorem Prefix.update {i : Fin n} (p : Prefix a i.val left gs) (k : ℕ) (g : Group)
    (atK : gs[k]? = some g) (eq : g.1 = (a.desc i).tree)
    (large : 1 < g.2.length) (shape : g.2.length = count a i)
    (cell : g.2[slot a i]? = some n) :
    Prefix a (i.val + 1) left (gs.set k (g.1, g.2.set (slot a i) i.val)) := by
  obtain ⟨j,atJ,tree,width⟩ := p.atGroup atK
  have same : key a j = key a i := by
    rw [key,key,ite_eq_right (show count a j ≠ 1 by omega),
      ite_eq_right (show count a i ≠ 1 by omega),← tree,eq]
  rw [same] at atJ
  have hs := seen_step a i
  rw [ite_eq_left (List.mem_iff_getElem?.mpr ⟨k,atJ⟩)] at hs
  have hk := (List.getElem?_eq_some_iff.mp atK).choose
  have hr := (List.getElem?_eq_some_iff.mp cell).choose
  refine ⟨by simp [hs,p.len],?_,?_⟩
  · refine Eq.trans ?_ p.spent
    unfold cost
    rw [List.map_set,List.length_set]
    have retain : (gs.map fun x => x.2.length).set k g.2.length =
        (gs.map fun x => x.2.length) := by
      apply List.ext_getElem?
      intro l
      by_cases e : k = l
      · subst l
        simp [hk,(List.getElem?_eq_some_iff.mp atK).choose_spec]
      · simp [e]
    rw [retain]
  intro u hu
  rw [hs]
  by_cases e : u = i
  · subst u
    exact ⟨k,(g.1,g.2.set (slot a i) i.val),atJ,by simp [hk],eq,by simp [shape],by simp [hr]⟩
  have lt : u.val < i.val := by omega
  obtain ⟨l,x,hl,hx,root,len,occ⟩ := p.placed u lt
  by_cases kl : k = l
  · subst l
    have xx := Option.some.inj (hx.symm.trans atK)
    subst x
    have diff : slot a i ≠ slot a u := by
      intro e
      rw [e,occ] at cell
      exact (Nat.ne_of_lt u.isLt) (Option.some.inj cell)
    exact ⟨k,(g.1,g.2.set (slot a i) i.val),hl,by simp [hk],root,by simp [len],
      by simp [diff,occ]⟩
  exact ⟨l,x,hl,by simp [kl,hx],root,len,occ⟩

theorem Prefix.next {i : Fin n} {next : ℕ} {gs' : Packed}
    (p : Prefix a i.val left gs)
    (h : Step n i.val (a.desc i).tree (count a i) (slot a i) left gs next gs') :
    Prefix a (i.val + 1) next gs' := by
  cases h with
  | fresh next hr empty budget => exact p.allocate next hr (p.newKey hr empty) budget
  | reuse k g atK eq large shape cell => exact p.update k g atK eq large shape cell
theorem all_seen (a : Tables n) : seen a n = order a := by
  simp [seen,order,List.take_of_length_le]

abbrev Cells (x : Packed) := Σ k : Fin x.length, Fin (x[k.val].2.length)

theorem cellCount (x : Packed) : Fintype.card (Cells x) = cost x := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← List.sum_ofFn]
  unfold cost
  have h : (List.ofFn fun k : Fin x.length => x[k.val].2.length) =
      x.map (fun g => g.2.length) := by
    conv => rhs; rw [← List.ofFn_getElem (xs := x),List.map_ofFn]
    rfl
  rw [h]

namespace Prefix
variable (p : Prefix a n left gs)

include p in
theorem size : gs.length = (order a).length := by simpa [all_seen] using p.len

def group (i : Fin n) : Fin gs.length :=
  ⟨index a i,by rw [p.size]; exact WhirTableSlots.lt a i⟩

theorem contents (i : Fin n) :
    let g := gs[(p.group i).val]
    g.1 = (a.desc i).tree ∧ g.2.length = count a i ∧ g.2[slot a i]? = some i.val := by
  obtain ⟨k,g,hk,hg,rest⟩ := p.placed i i.isLt
  rw [all_seen] at hk
  have nd : (order a).Nodup := all_seen a ▸ seen_unique a n
  have eq : (p.group i).val = k := locate nd hk
  rw [← eq] at hg
  rw [List.getElem?_eq_getElem (p.group i).isLt] at hg
  simpa only [Option.some.inj hg] using rest

def target (i : Fin n) : Cells gs := ⟨p.group i,slot a i,
  (List.getElem?_eq_some_iff.mp (p.contents i).2.2).choose⟩

def lookup (z : Cells gs) : ℕ := gs[z.1.val].2[z.2.val]

theorem entry (i : Fin n) : lookup (p.target i) = i.val :=
  (List.getElem?_eq_some_iff.mp (p.contents i).2.2).choose_spec

theorem unique : Function.Injective p.target := by
  intro i j h
  exact Fin.ext ((p.entry i).symm.trans ((congrArg lookup h).trans (p.entry j)))

theorem covered : Function.Surjective p.target := by
  have h := Fintype.card_le_of_injective p.target p.unique
  rw [Fintype.card_fin,cellCount] at h
  refine ((Fintype.bijective_iff_injective_and_card _).mpr ⟨p.unique,?_⟩).2
  rw [Fintype.card_fin,cellCount]
  have := p.spent
  omega
include p in
theorem agree (i j : Fin n) (h : key a i = key a j) : count a i = count a j := by
  have eq : p.group i = p.group j := Fin.ext ((shared a i j).mpr h)
  exact (p.contents i).2.1.symm.trans ((congrArg (fun k : Fin gs.length =>
    gs[k.val].2.length) eq).trans (p.contents j).2.1)

include p in
theorem distinct (i j : Fin n) (h : key a i = key a j) (s : slot a i = slot a j) :
    i = j := by
  have eq : p.group i = p.group j := Fin.ext ((shared a i j).mpr h)
  have hi := (p.contents i).2.2
  simp only [eq,s] at hi
  exact Fin.ext (Option.some.inj (hi.symm.trans (p.contents j).2.2))

include p in
theorem valid {cap : ℕ} (n0 : 0 < n) (heights : ∀ i, 0 < a.rows i ∧ a.rows i ≤ cap) :
    Valid a cap := by
  have range : ∀ i, slot a i < count a i := by
    intro i
    rw [← (p.contents i).2.1]
    exact (List.getElem?_eq_some_iff.mp (p.contents i).2.2).choose
  refine ⟨n0,heights,range,p.agree,p.distinct,?_⟩
  intro i
  have image : (members a i).image (slot a) = Finset.range (count a i) := by
    ext s
    rw [Finset.mem_image,Finset.mem_range]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact (range j).trans_eq (p.agree j i (Finset.mem_filter.mp hj).2)
    intro hs
    let z : Cells gs := ⟨p.group i,s,hs.trans_eq (p.contents i).2.1.symm⟩
    obtain ⟨j,hj⟩ := p.covered z
    refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(shared a j i).mp ?_⟩,?_⟩
    · exact congrArg (fun x : Cells gs => x.1.val) hj
    · exact congrArg (fun x : Cells gs => x.2.val) hj
  have h := congrArg Finset.card image
  rw [Finset.card_range,Finset.card_image_of_injOn] at h
  · exact h
  intro j hj k hk
  exact p.distinct j k ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hk).2.symm)

variable {cap : ℕ}

include p in
theorem packed (ok : Valid a cap) (i : Fin n) :
    gs[index a i]? = some ((a.desc i).tree,List.ofFn fun s => (table a ok i s).val) := by
  have start : gs[index a i]? = some gs[(p.group i).val] :=
    List.getElem?_eq_getElem (p.group i).isLt
  rw [start]
  refine congrArg some (Prod.ext (p.contents i).1 ?_)
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using (p.contents i).2.1
  intro j _ hj
  rw [List.getElem_ofFn]
  let s : Fin (count a i) := ⟨j,by simpa using hj⟩
  obtain ⟨same,loc⟩ := member a ok i s
  have eq : p.group (table a ok i s) = p.group i := Fin.ext ((shared a _ _).mpr same)
  have there := (p.contents (table a ok i s)).2.2
  simp only [eq,loc] at there
  exact (List.getElem?_eq_some_iff.mp there).choose_spec
end Prefix
end
end FormalProof4FHE.HasteBoots.HayateRustGroups
