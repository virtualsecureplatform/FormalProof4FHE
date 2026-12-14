module
public import FormalProof4FHE.HasteBoots.WhirJointSource
import all Init.Data.String.Defs

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirLiftCache
open InputIndexedOracle NativeTranscript
open TranscriptFrame (littleEndian littleEndian_length fromLittleEndian fromLittleEndian_littleEndian)
open NativeRootMessage (Digest)
open WhirMultiProof (Descriptor Raw Cache Safe Verified binding resolve word targets target_mem
  Collision Adds standalone raw raw_len raw_inj array array_inj baseValue)
open WhirCacheAgreement (Extends resolve_same word_same)
open WhirFoldTransfer (layout)
open WhirJointList (Word)
open scoped Classical
noncomputable section

def singleTag := utf8 "HasteBoots LiftWHIR bound root v2"
def groupTag := utf8 "HasteBoots LiftWHIR group bound root v2"

def prefixBytes (ctx : Digest) (tag : Input) :=
  littleEndian 8 tag.length ++ tag ++ List.ofFn ctx

def single (ctx tree : Digest) := prefixBytes ctx singleTag ++ List.ofFn tree
def group (ctx : Digest) (d : Descriptor) :=
  prefixBytes ctx groupTag ++ List.ofFn d.tree ++ littleEndian 4 d.slot.val ++ littleEndian 4 d.count.val

def bound (ctx : Digest) (d : Descriptor) :=
  if d.count = 1 ∧ d.slot = 0 then single ctx d.tree else group ctx d

theorem different (ctx tree : Digest) (d : Descriptor) : single ctx tree ≠ group ctx d := by
  intro eq
  have size := congrArg List.length eq
  simp only [single,group,prefixBytes,List.length_append,List.length_ofFn,littleEndian_length] at size
  have h : singleTag.length = 33 := by decide +kernel
  have k : groupTag.length = 39 := by decide +kernel
  omega

theorem group_inj (ctx : Digest) : Function.Injective (group ctx) := by
  intro a b eq
  unfold group at eq
  have inj (x y : Fin (2^32)) (h : littleEndian 4 x.val = littleEndian 4 y.val) : x = y := by
    have he := congrArg fromLittleEndian h
    rw [fromLittleEndian_littleEndian _ _ x.isLt,fromLittleEndian_littleEndian _ _ y.isLt] at he
    exact Fin.ext he
  obtain ⟨h,count⟩ := List.append_inj eq (by simp [littleEndian_length])
  obtain ⟨h,slot⟩ := List.append_inj h (by simp)
  have tree := List.ofFn_injective (List.append_cancel_left h)
  have slots := inj _ _ slot
  have counts := inj _ _ count
  cases a
  cases b
  congr

theorem bound_inj (ctx : Digest) : Function.Injective (bound ctx) := by
  intro a b eq
  unfold bound at eq
  split_ifs at eq with ha hb hb
  · have tree : a.tree = b.tree := List.ofFn_injective (List.append_cancel_left eq)
    have count := ha.1.trans hb.1.symm
    have slot := ha.2.trans hb.2.symm
    cases a
    cases b
    congr
  · exact (different _ _ _ eq).elim
  · exact (different _ _ _ eq.symm).elim
  · exact group_inj ctx eq

variable {r g b k : ℕ}
abbrev Block (r k : ℕ) := Fin r → Fin (2^k) → Raw

def column (ctx : Digest) (index : ℕ) (v : Block r k) :=
  utf8 "LWH1" ++ List.ofFn ctx ++ littleEndian 8 index ++ littleEndian 8 (r*2^k) ++ array (array raw) v

theorem column_inj (ctx : Digest) (index : ℕ) :
    Function.Injective (column (r := r) (k := k) ctx index) :=
  fun _ _ eq => array_inj (WhirMultiProof.array_len raw raw_len) (array_inj raw_len raw_inj)
    (List.append_cancel_left eq)

structure Group where
  ctx : Digest
  commit : Digest
  rows : ℕ

variable (a : Group)
def descriptor (old : Cache) := resolve old (bound a.ctx) (standalone a.commit) a.commit

def protect (b : ℕ) (old : Cache) :=
  insert a.commit (targets old (descriptor a old).tree b)

theorem size (b : ℕ) (old : Cache) : (protect a b old).card ≤ 2^(b+1) := by
  unfold protect
  refine (Finset.card_insert_le _ _).trans ?_
  have h := WhirMultiProof.target_bound old (descriptor a old).tree b
  have pos : 0 < 2^(b+1) := by positivity
  omega

def blockAt (b k : ℕ) (old : Cache) (i : ℕ) : Block a.rows k :=
  word (column a.ctx) 0 old (descriptor a old).tree b i

variable {old final : Cache}
def Protected (b : ℕ) (old final : Cache) :=
  ¬ Collision old ∧ ¬ Adds old final (protect a b old)

theorem root_safe (ok : Protected a b old final) : Safe old final a.commit 0 := by
  refine ⟨ok.1,?_⟩
  rintro ⟨x,d,hd,hf,ho⟩
  have he : d = a.commit := by simpa [targets,WhirMultiProof.frozen] using hd
  exact ok.2 ⟨x,d,Finset.mem_insert.mpr (.inl he),hf,ho⟩

theorem tree_safe (ok : Protected a b old final) : Safe old final (descriptor a old).tree b := by
  refine ⟨ok.1,?_⟩
  rintro ⟨x,d,hd,hf,ho⟩
  exact ok.2 ⟨x,d,Finset.mem_insert.mpr (.inr hd),hf,ho⟩

theorem stable (le : Extends old final) (ok : Protected a b old final) (i : Fin (2^b)) :
    blockAt a b k old i = blockAt a b k final i := by
  have same : descriptor a old = descriptor a final :=
    resolve_same _ _ le (root_safe a ok) (target_mem (h := 0) (i := 0) le_rfl (by decide))
  unfold blockAt
  rw [← same]
  exact word_same _ _ le (tree_safe a ok) _ i.isLt

theorem authenticated (ok : Protected a b old final) (d : Descriptor)
    (link : final (bound a.ctx d) = some a.commit)
    (v : ℕ → Block a.rows k) (indices : List ℕ) (aux : List Digest)
    (proof : Verified (column a.ctx) v final d.tree b indices aux) :
    descriptor a old = d ∧ ∀ i ∈ indices, blockAt a b k old i = v i := by
  have eq : descriptor a old = d := WhirMultiProof.resolve_eq (root_safe a ok) (bound_inj _) _ _
    (target_mem (h := 0) (i := 0) le_rfl (by decide)) link
  refine ⟨eq,?_⟩
  rw [← eq] at proof
  exact binding _ _ 0 (column_inj _) (tree_safe a ok) proof

structure Groups (g r : ℕ) where
  group : Fin g → Group
  row : Fin r → Σ i : Fin g, Fin (group i).rows

variable (G : Groups g r)
def words (b k : ℕ) (old : Cache) : Word r b k := fun i j =>
  let row := G.row i
  let loc := (layout b k).symm j
  WhirPulled.lift (baseValue (blockAt (G.group row.1) b k old loc.1 row.2 loc.2))

theorem words_same (le : Extends old final)
    (ok : ∀ j, Protected (G.group j) b old final) :
    words G b k old = words G b k final := by
  funext i j
  simp only [words]
  rw [stable _ le (ok _) ((layout b k).symm j).1]

theorem sampled (i : Fin r) (j : Fin (2^b)) (l : Fin (2^k))
    (ok : Protected (G.group (G.row i).1) b old final) (d : Descriptor)
    (link : final (bound (G.group (G.row i).1).ctx d) = some (G.group (G.row i).1).commit)
    (v : ℕ → Block (G.group (G.row i).1).rows k) (indices : List ℕ) (aux : List Digest)
    (proof : Verified (column (G.group (G.row i).1).ctx) v final d.tree b indices aux)
    (mem : j.val ∈ indices) :
    words G b k old i (layout b k (j,l)) =
      WhirPulled.lift (baseValue (v j (G.row i).2 l)) := by
  simp only [words,Equiv.symm_apply_apply]
  rw [(authenticated _ ok d link v indices aux proof).2 j mem]

end
end FormalProof4FHE.HasteBoots.WhirLiftCache
