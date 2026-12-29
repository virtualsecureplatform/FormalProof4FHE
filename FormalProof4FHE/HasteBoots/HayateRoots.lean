module
public import FormalProof4FHE.HasteBoots.HayateBlocks
public import FormalProof4FHE.HasteBoots.WhirLiftCache

@[expose] public section
/-!
# Recovering group descriptors from public commitments

LiftWHIR hashes a descriptor even for a singleton. For plain WHIR
a singleton's commitment is the tree root itself. In that case
the root computation in a positive-depth multiproof distinguishes
a tree hash from a descriptor hash. The protected set is defined
using only the public commitment and the earlier cache. The
reader can recover the context along with the descriptor, so it
does not need a separate parameter query at the first draw.
-/
namespace FormalProof4FHE.HasteBoots.HayateRoots

open NativeRootMessage (Digest)
open WhirMultiProof (Descriptor Cache Collision Adds targets standalone resolve Safe)
open WhirCacheAgreement (Extends resolve_same word_same)
open HayateLeaves (Tree Codec)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

variable {P : Type} (lift : Bool) (ctx : Digest)

def header := if lift then WhirLiftCache.bound ctx else WhirMultiProof.bound ctx

theorem injective : Function.Injective (header lift ctx) := by
  cases lift
  · exact WhirMultiProof.bound_inj _
  exact WhirLiftCache.bound_inj _

def stamped (u : Digest × Descriptor) := header lift u.1 u.2

open WhirLiftCache (prefixBytes single group singleTag groupTag)
open TranscriptFrame (littleEndian_length)

theorem grouped {x y : Digest} (tag : InputIndexedOracle.Input) (p q : Descriptor)
    (eq : prefixBytes x tag ++ List.ofFn p.tree ++ TranscriptFrame.littleEndian 4 p.slot.val ++
      TranscriptFrame.littleEndian 4 p.count.val =
      prefixBytes y tag ++ List.ofFn q.tree ++ TranscriptFrame.littleEndian 4 q.slot.val ++
      TranscriptFrame.littleEndian 4 q.count.val) :
    x = y := by
  obtain ⟨h,_⟩ := List.append_inj eq (by simp [prefixBytes,littleEndian_length])
  obtain ⟨h,_⟩ := List.append_inj h (by simp [prefixBytes])
  obtain ⟨h,_⟩ := List.append_inj h (by simp [prefixBytes])
  exact List.ofFn_injective (List.append_cancel_left h)

theorem disjoint (x y t : Digest) (q : Descriptor) : single x t ≠ group y q := by
  intro eq
  have size := congrArg List.length eq
  simp only [single,group,prefixBytes,List.length_append,List.length_ofFn,littleEndian_length] at size
  have h : singleTag.length = 33 := by decide +kernel
  have k : groupTag.length = 39 := by decide +kernel
  omega

theorem context {x y : Digest} (p q : Descriptor) (eq : header lift x p = header lift y q) :
    x = y := by
  cases lift
  · exact grouped WhirMultiProof.boundTag p q eq
  change WhirLiftCache.bound x p = WhirLiftCache.bound y q at eq
  unfold WhirLiftCache.bound at eq
  split_ifs at eq
  · obtain ⟨h,_⟩ := List.append_inj eq (by simp [prefixBytes])
    exact List.ofFn_injective (List.append_cancel_left h)
  · exact (disjoint _ _ _ _ eq).elim
  · exact (disjoint _ _ _ _ eq.symm).elim
  · exact grouped groupTag p q eq

theorem recovered : Function.Injective (stamped lift) := by
  rintro ⟨x,p⟩ ⟨y,q⟩ eq
  change header lift x p = header lift y q at eq
  obtain rfl := context lift p q eq
  obtain rfl := injective _ _ eq
  rfl

variable (old : Cache) (commit : Digest) (b : ℕ) (final : Cache)

def descriptor (lift : Bool) (_ctx : Digest) (old : Cache) (commit : Digest) :=
  (resolve old (stamped lift) (0,standalone commit) commit).2

def watch := insert commit (targets old (descriptor lift ctx old commit).tree b)

theorem limit : (watch lift ctx old commit b).card ≤ 2^(b+1) := by
  unfold watch
  refine (Finset.card_insert_le _ _).trans ?_
  have h := WhirMultiProof.target_bound old (descriptor lift ctx old commit).tree b
  have pos : 0 < 2^(b+1) := by positivity
  omega

def bad := Collision old ∨ Adds old final (watch lift ctx old commit b)

def linked (d : Descriptor) :=
  if lift then final (WhirLiftCache.bound ctx d) = some commit
  else WhirMultiProof.BoundTo ctx final commit d

variable (ok : ¬ bad lift ctx old commit b final)
include ok

theorem top : Safe old final commit 0 := by
  refine ⟨(not_or.mp ok).1,?_⟩
  rintro ⟨x,y,mem,hf,ho⟩
  have eq : y = commit := by simpa [targets,WhirMultiProof.frozen] using mem
  exact ok (Or.inr ⟨x,y,Finset.mem_insert.mpr (Or.inl eq),hf,ho⟩)

theorem inner : Safe old final (descriptor lift ctx old commit).tree b := by
  refine ⟨(not_or.mp ok).1,?_⟩
  rintro ⟨x,y,mem,hf,ho⟩
  exact ok (Or.inr ⟨x,y,Finset.mem_insert.mpr (Or.inr mem),hf,ho⟩)

theorem identified (d : Descriptor) (link : linked lift ctx commit final d)
    (positive : 0 < b) {e : Codec P} {z : HayateLeaves.Reply P} {indices : List ℕ}
    (checked : (Tree.mk old d.tree).checked e b final indices z) :
    descriptor lift ctx old commit = d := by
  have safe := top _ _ _ _ _ _ ok
  have mem : commit ∈ targets old commit 0 :=
    WhirMultiProof.target_mem (h := 0) (i := 0) le_rfl (by decide)
  have found (h : final (header lift ctx d) = some commit) :
      descriptor lift ctx old commit = d :=
    congrArg Prod.snd (WhirMultiProof.resolve_eq safe (recovered lift)
      (0,standalone commit) (ctx,d) mem h)
  cases lift
  · rcases (show WhirMultiProof.BoundTo ctx final commit d from link) with rfl|h
    · obtain ⟨_,_,hc⟩ := checked
      obtain ⟨q,hq⟩ := WhirMultiProof.root_query positive (Bool.and_eq_true_iff.mp hc).2
      have known : old (WhirMultiProof.node (0+b) 0 q) = some commit := by
        by_contra ne
        exact safe.stable ⟨_,_,mem,hq,ne⟩
      have none : ¬ ∃ u, old (stamped false u) = some commit := by
        rintro ⟨⟨x,p⟩,hp⟩
        have ne : WhirMultiProof.bound x p ≠ WhirMultiProof.node (0+b) 0 q := by
          intro eq
          have len := congrArg List.length eq
          rw [WhirMultiProof.bound_length,WhirMultiProof.node_length] at len
          omega
        exact safe.unique ⟨_,_,_,ne,hp,known⟩
      rw [descriptor,resolve,dite_eq_right none]
    exact found h
  exact found link

theorem unchanged (le : Extends old final) :
    descriptor lift ctx old commit = descriptor lift ctx final commit :=
  congrArg Prod.snd (resolve_same (stamped lift) (0,standalone commit) le (top _ _ _ _ _ _ ok)
    (WhirMultiProof.target_mem (h := 0) (i := 0) le_rfl (by decide)))

theorem stable (le : Extends old final) (e : Codec P) (i : Fin (2^b)) :
    (Tree.mk old (descriptor lift ctx old commit).tree).data e b i.val =
      (Tree.mk final (descriptor lift ctx final commit).tree).data e b i.val := by
  rw [← unchanged _ _ _ _ _ _ ok le]
  exact congrArg e.recover (word_same (fun _ => id) [] le (inner _ _ _ _ _ _ ok) _ i.isLt)

end
end FormalProof4FHE.HasteBoots.HayateRoots
