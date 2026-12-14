module
public import FormalProof4FHE.HasteBoots.WhirTableBytes

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirTableProof
open NativeRootMessage (Digest)
open WhirTableSlots (Tables Valid count table key member same_tree order index)
open WhirTableRows (columns groups concatenate)
open WhirLiftCache (Block column bound)
open WhirMultiProof (Cache Raw raw Verified hashLeaves)
open WhirTableBytes (flat encoded)
open WhirVeilWire (blocks)
open TranscriptFrame (littleEndian)
open InputIndexedOracle (Input)
open NativeTranscript (utf8)
noncomputable section

variable {n cap : ℕ} (a : Tables n) (ok : Valid a cap)
    (values : ∀ i, ℕ → Block (a.rows i) 1)

theorem same_table {i j : Fin n} (eq : key a i = key a j)
    (s : Fin (count a i)) (t : Fin (count a j)) (pos : s.val = t.val) :
    table a ok i s = table a ok j t := by
  obtain ⟨ki,si⟩ := member a ok i s
  obtain ⟨kj,sj⟩ := member a ok j t
  exact ok.distinct _ _ (ki.trans (eq.trans kj.symm)) (si.trans (pos.trans sj.symm))

theorem same_flat {i j : Fin n} (eq : key a i = key a j) (b : ℕ) :
    flat a ok values i b = flat a ok values j b := by
  unfold flat
  apply congrArg List.flatten
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using ok.agree i j eq
  intro l hi hj
  rw [List.getElem_ofFn,List.getElem_ofFn]
  rw [same_table a ok eq _ ⟨l,by simpa using hj⟩ rfl]

def bytes (ctx : Digest) (b : ℕ) (xs : List Raw) :=
  utf8 "LWH1" ++ List.ofFn ctx ++ littleEndian 8 b ++ littleEndian 8 xs.length ++ xs.flatMap raw

theorem hashes {A B : Type} {enc : ℕ → A → Input} {other : ℕ → B → Input}
    {x : ℕ → A} {y : ℕ → B} (old : Cache) (js : List ℕ)
    (eq : ∀ j ∈ js, enc j (x j) = other j (y j)) :
    hashLeaves enc x old js = hashLeaves other y old js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [hashLeaves,hashLeaves,eq j (by simp),ih (fun l hl => eq l (List.mem_cons_of_mem _ hl))]

variable (paths : Fin (order a).length → List Digest)
    (mask : ℕ → Block 4 1) (aux : List Digest) (old : Cache) (root : Digest) (xs : Input)

def path (i : Fin n) := paths ⟨index a i,WhirTableSlots.lt a i⟩

open WhirTableSlots (members)

theorem included (i : Fin n) : i ∈ members a i := by simp [members]

def first (i : Fin n) := (members a i).min' ⟨i,included a i⟩
def representatives := Finset.univ.image (first a)

theorem covers (i : Fin n) : ∃ j ∈ representatives a, key a i = key a j :=
  ⟨first a i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,
    (Finset.mem_filter.mp (Finset.min'_mem _ _ : first a i ∈ members a i)).2.symm⟩

theorem earliest (i : Fin n) (hi : i ∈ representatives a) (j : Fin n) (h : key a i = key a j) : i ≤ j := by
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hi
  have mem : first a t ∈ members a t := Finset.min'_mem _ _
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    h.symm.trans (Finset.mem_filter.mp mem).2⟩ : j ∈ members a t)

theorem unique : Set.InjOn (key a) (representatives a) := by
  intro i hi j hj eq
  exact le_antisymm (earliest a i hi j eq) (earliest a j hj i eq.symm)

include ok in
theorem slot_sum : ∑ i ∈ representatives a, count a i = n :=
  WhirTableSlots.exhausted a ok _ (unique a) (covers a)

include ok in
theorem table_limit : n ≤ ∑ i, a.rows i := by
  simpa using Finset.sum_le_sum (s := Finset.univ) (f := fun _ => 1)
    (g := a.rows) (fun i _ => (ok.sizes i).1)

/-- Each shared tree is checked once, using the concatenated values and
the multiproof at its first-seen position. All table bindings are checked. -/
def Accepted :=
  (∀ i, old (bound a.ctx (a.desc i)) = some (a.commit i)) ∧
  (∀ j ∈ representatives a, Verified (bytes a.ctx) (flat a ok values j) old (a.desc j).tree 19 (blocks xs) (path a paths j)) ∧
  Verified (column a.ctx) mask old root 19 (blocks xs) aux

theorem checked
    (h : Accepted a ok values paths mask aux old root xs) :
    WhirMainColumns.Checked (groups a ok) (columns a ok values paths mask aux) old a.ctx root xs := by
  obtain ⟨bindings,verified,masked⟩ := h
  refine ⟨?_,masked⟩
  intro i
  obtain ⟨j,hj,eq⟩ := covers a i
  obtain ⟨leaves,hl,hc⟩ := verified j hj
  refine ⟨bindings i,leaves,?_,?_⟩
  · exact (hashes (enc := column a.ctx) (x := concatenate a ok values i)
      (other := bytes a.ctx) (y := flat a ok values j) old (blocks xs)
      (fun b _ => by rw [encoded,same_flat a ok values eq]; rfl)).trans hl
  · have hp : path a paths i = path a paths j :=
      congrArg paths (Fin.ext ((WhirTableSlots.shared a i j).mpr eq))
    change WhirMultiProof.check old (a.desc i).tree 19 (blocks xs) leaves (path a paths i) = true
    rw [same_tree a eq,hp]
    exact hc

theorem exact_check :
    Accepted a ok values paths mask aux old root xs ↔
    WhirMainColumns.Checked (groups a ok) (columns a ok values paths mask aux) old a.ctx root xs := by
  refine ⟨checked a ok values paths mask aux old root xs,?_⟩
  rintro ⟨checks,masked⟩
  refine ⟨fun i => (checks i).1,?_,masked⟩
  intro i _
  obtain ⟨leaves,hl,hc⟩ := (checks i).2
  refine ⟨leaves,?_,hc⟩
  exact (hashes (enc := bytes a.ctx) (x := flat a ok values i)
    (other := column a.ctx) (y := concatenate a ok values i) old (blocks xs)
    (fun b _ => (encoded a ok values i b).symm)).trans hl

end
end FormalProof4FHE.HasteBoots.WhirTableProof
