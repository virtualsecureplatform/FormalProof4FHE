module
public import FormalProof4FHE.HasteBoots.WhirBatchBridge

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirGroupSlots
open WhirMultiProof (Descriptor)
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section

abbrev Row := Fin 4
abbrev Info := Row → Descriptor
abbrev Key := Row ⊕ Digest

variable (d : Info)

/-- Standalone trees never merge, even for identical digests. -/
def key (i : Row) : Key :=
  if (d i).count.val = 1 then .inl i else .inr (d i).tree

structure Table where
  keys : List Key
  width : Key → ℕ
  owner : Key → ℕ → Option Row

def empty : Table := ⟨[],fun _ => 0,fun _ _ => none⟩

def put (t : Table) (i : Row) : Table :=
  let k := key d i
  ⟨if k ∈ t.keys then t.keys else t.keys ++ [k],
    fun a => if a = k then (d i).count.val else t.width a,
    fun a j => if a = k ∧ j = (d i).slot.val then some i else t.owner a j⟩

def Valid (t : Table) (i : Row) :=
  (d i).slot.val < (d i).count.val ∧
  (key d i ∈ t.keys → t.width (key d i) = (d i).count.val) ∧
  t.owner (key d i) (d i).slot.val = none

def fill : Table → List Row → Option Table
  | t, [] => some t
  | t, i::is => if Valid d t i then fill (put d t i) is else none

def Placed (t : Table) (i : Row) :=
  key d i ∈ t.keys ∧ t.width (key d i) = (d i).count.val ∧
    (d i).slot.val < (d i).count.val ∧ t.owner (key d i) (d i).slot.val = some i

def Sound (t : Table) :=
  ∀ a j i, t.owner a j = some i → key d i = a ∧ (d i).slot.val = j

def Full (t : Table) := ∀ a ∈ t.keys, ∀ j < t.width a, ∃ i, t.owner a j = some i

def Accepted (t : Table) :=
  fill d empty (List.ofFn id) = some t ∧ Full t

variable {t out : Table} {i j : Row}

theorem keep (ok : Valid d t i) (h : Placed d t j) : Placed d (put d t i) j := by
  obtain ⟨mem,width,lt,slot⟩ := h
  have ne : ¬ (key d j = key d i ∧ (d j).slot.val = (d i).slot.val) := by
    rintro ⟨a,b⟩
    rw [a,b,ok.2.2] at slot
    contradiction
  refine ⟨?_,?_,lt,?_⟩
  · simp only [put]; split <;> simp [mem]
  · simp only [put]
    split
    next same =>
      have agree := ok.2.1 (same ▸ mem)
      rw [← agree,← same,width]
    · exact width
  · simp only [put,ite_eq_right ne,slot]

theorem added (ok : Valid d t i) : Placed d (put d t i) i := by
  refine ⟨?_,by simp [put],ok.1,by simp [put]⟩
  simp only [put]
  split <;> simp_all

theorem valid_owner (h : Sound d t) (r : Row) : Sound d (put d t r) := by
  intro a j i eq
  simp only [put] at eq
  split at eq
  next both =>
    cases Option.some.inj eq
    exact ⟨both.1.symm,both.2.symm⟩
  · exact h _ _ _ eq

theorem invariant {xs : List Row} (ok : fill d t xs = some out) (snd : Sound d t) :
    Sound d out ∧ ∀ r, r ∈ xs ∨ Placed d t r → Placed d out r := by
  induction xs generalizing t with
  | nil =>
    simp only [fill,Option.some.injEq] at ok
    subst out
    exact ⟨snd,fun _ h => h.resolve_left (by simp)⟩
  | cons a xs ih =>
    rw [fill] at ok
    split at ok
    next v =>
      obtain ⟨h,step⟩ := ih ok (valid_owner d snd a)
      refine ⟨h,fun r hr => step r ?_⟩
      rcases hr with mem|old
      · rcases List.mem_cons.mp mem with rfl|tail
        · exact .inr (added d v)
        · exact .inl tail
      · exact .inr (keep d v old)
    · contradiction

theorem complete (ok : Accepted d t) : Sound d t ∧ ∀ r, Placed d t r := by
  obtain ⟨h,all⟩ := invariant d ok.1 (by simp [Sound,empty])
  exact ⟨h,fun r => all r (.inl (List.mem_ofFn.mpr ⟨r,rfl⟩))⟩

def member (t : Table) (a : Key) (j : ℕ) := (t.owner a j).getD 0

theorem selected (ok : Accepted d t) (r : Row) :
    member t (key d r) (d r).slot.val = r := by
  rw [member,((complete d ok).2 r).2.2.2]; rfl

theorem reverse (ok : Accepted d t) {a : Key} (mem : a ∈ t.keys) (j : Fin (t.width a)) :
    key d (member t a j.val) = a ∧ (d (member t a j.val)).slot.val = j.val := by
  obtain ⟨r,hr⟩ := ok.2 a mem j.val j.isLt
  rw [member,hr]
  exact (complete d ok).1 _ _ _ hr

theorem width_le (ok : Accepted d t) (r : Row) : (d r).count.val ≤ 4 := by
  obtain ⟨mem,width,_⟩ := (complete d ok).2 r
  let f := fun j : Fin (t.width (key d r)) => member t (key d r) j.val
  have inj : Function.Injective f := by
    intro i j eq
    apply Fin.ext
    exact (reverse d ok mem i).2.symm.trans
      ((congrArg (fun u => (d u).slot.val) eq).trans (reverse d ok mem j).2)
  simpa only [Row,Fintype.card_fin,width] using Fintype.card_le_of_injective f inj

open WhirMultiProof (Cache Raw Verified BoundTo standalone bound plain plain_inj metadata GroupProof)
open WhirCacheAgreement (Commitments All)
open WhirBatchBridge (base project)

def root : Key → Digest
  | .inl i => (d i).tree
  | .inr h => h

theorem tree (i : Row) : root d (key d i) = (d i).tree := by
  unfold key
  split <;> rfl

abbrev Blocks := Row → ℕ → Fin 4 → Raw

def grouped (t : Table) (blocks : Blocks) (a : Key) (pos : ℕ) (j : Fin (t.width a)) :=
  blocks (member t a j.val) pos

def Matches (c : Commitments) (final : Cache) (i : Row) :=
  if (d i).count.val = 1 ∧ (d i).slot.val = 0 then (d i).tree = c.roots i
  else final (bound c.ctx (d i)) = some (c.roots i)

structure Checked (t : Table) (c : Commitments) (final : Cache)
    (blocks : Blocks) (js : List ℕ) : Prop where
  slots : Accepted d t
  roots : ∀ i, Matches d c final i
  proofs : ∃ aux : Fin t.keys.length → List Digest, ∀ j : Fin t.keys.length,
    Verified (fun i => plain c.ctx i) (grouped t blocks (t.keys.get j))
      final (root d (t.keys.get j)) 15 js (aux j)

variable {c : Commitments} {old final : Cache} {blocks : Blocks} {js : List ℕ}

theorem bound_to (ok : Matches d c final i) : BoundTo c.ctx final (c.roots i) (d i) := by
  unfold Matches at ok
  split at ok
  next h =>
    left
    have a : (d i).slot = 0 := Fin.ext h.2
    have b : (d i).count = 1 := Fin.ext h.1
    rw [← ok,standalone,← a,← b]
  · exact .inr ok

def cells (c : Commitments) (old : Cache) (u : Row) (index : ℕ) : Fin 4 → Raw :=
  (base c old u).proof.data c.ctx 15 index (base c old u).slot

theorem authenticated (held : All c old final) (ok : Checked d t c final blocks js) (u : Row) :
    metadata c.ctx old (c.roots u) = d u ∧ ∀ l ∈ js, cells c old u l = blocks u l := by
  obtain ⟨mem,width,lt,_⟩ := (complete d ok.slots).2 u
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp mem
  obtain ⟨aux,proofs⟩ := ok.proofs
  have ver := proofs j
  rw [hj,tree] at ver
  unfold grouped at ver
  generalize gen : t.width (key d u) = size at ver
  rw [width] at gen
  subst size
  obtain ⟨descEq,hit⟩ := WhirMerkleCache.openings (by decide : 0 < 15)
    (held.2 u).1 (held.2 u).2 _ _ 0 _ _ _ _ (fun i => plain_inj c.ctx i _ _)
    (bound_to d (ok.roots u)) ver
  refine ⟨descEq,?_⟩
  intro l hl
  unfold cells base
  rw [descEq,project,dite_eq_left lt]
  simp only [GroupProof.data,hit l hl,selected d ok.slots u]

end
end FormalProof4FHE.HasteBoots.WhirGroupSlots
