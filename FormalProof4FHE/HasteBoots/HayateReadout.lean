module
public import FormalProof4FHE.HasteBoots.HayateDeclarations
public import FormalProof4FHE.HasteBoots.HayateDatabase

@[expose] public section
/-!
# Shared-database readout for the native commitments

These probes read the source matrices and all five extension words
from one database. They are functions of the public layout, contexts
and digests. Neither opening indices nor replies enter their definition.
Any deterministic function of the words uses the same watch bound.
-/
namespace FormalProof4FHE.HasteBoots.HayateReadout

open NativeRootMessage (Digest)
open WhirMultiProof (Cache targets)
open WhirCacheAgreement (word_same)
open HayateDatabase (Probe)
open HayateLeaves (Tree decode extension)
open HayateCandidates (Word)
open HayateBundles (Matrix)
open HayateTables (Layout)
open HayateEta (beta)
open HayateSuffix (bits)
open HayateDeclarations (depths)
open HayateAuthenticated (Main Key)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 300000

variable {n r g : ℕ}

def ext (ctx root : Digest) (round b k : ℕ) (small : b ≤ 21) : Probe (Word b k) (2^22) where
  read old j lane := decode ((Tree.mk old root).data (extension ctx round k) b j.val lane)
  watch old := targets old root b
  bound old := (HayateSnapshots.tree root b small).small old
  stable old final le free safe := by
    funext j lane
    have h := word_same (fun _ => id) [] le
      (root := root) (depth := b) ⟨free,safe⟩ j.val j.isLt
    unfold Tree.data
    rw [h]

def rows (a : Layout n) (sz : a.size = r) (b : ℕ) (small : b ≤ 21) :
    Probe (Matrix (2^b) r) (n * 2^22) where
  read old i := a.frozen (fun _ => old) b (i.cast sz.symm)
  watch old := univ.biUnion (fun i => HayateRoots.watch a.lift a.ctx old (a.commit i) b)
  bound old := by
    refine card_biUnion_le.trans ((sum_le_sum (fun i _ =>
      (HayateSnapshots.group a.lift a.ctx (a.commit i) b small).small old)).trans ?_)
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  stable old final le free safe := by
    have good : ¬ a.loss (fun _ => old) b final := by
      rintro ⟨i,c|⟨x,y,mem,hf,ho⟩⟩
      · exact free c
      exact safe ⟨x,y,mem_biUnion.mpr ⟨i,mem_univ _,mem⟩,hf,ho⟩
    funext i
    exact congrFun (a.unchanged _ _ _ good (fun _ => le)) _

variable (prof : Protocol16BlowupProfile)

abbrev Rotation (r : ℕ) :=
  Matrix (HayatePcs.mainSize prof) r × Word (bits prof true 1) 4 ×
  Word (bits prof true 2) 4 × Word (bits prof true 3) 4

abbrev Switch (g : ℕ) :=
  Matrix (HayateKey.size prof) (26*g+13) × Word (bits prof false 1) 3 × Word (bits prof false 2) 2

def rotation (a : Layout n) (sz : a.size = r) (ctx one two three : Digest) :
    Probe (Rotation prof r) (n*2^22 + (2^22 + (2^22 + 2^22))) :=
  (rows a sz _ (depths prof).1).pair
    ((ext ctx one 1 _ 4 (depths prof).2.2.1).pair
      ((ext ctx two 2 _ 4 (depths prof).2.2.2.1).pair
        (ext ctx three 3 _ 4 (depths prof).2.2.2.2.1)))

def switching (a : Layout n) (sz : a.size = 26*g+13) (one two : Digest) :
    Probe (Switch prof g) (n*2^22 + (2^22 + 2^22)) :=
  (rows a sz _ (depths prof).2.1).pair
    ((ext a.ctx one 1 _ 3 (depths prof).2.2.2.2.2.1).pair
      (ext a.ctx two 2 _ 2 (depths prof).2.2.2.2.2.2))

theorem limit {l : ℕ} (total : n+l+5 ≤ 2^18) :
    n*2^22 + (2^22 + (2^22 + 2^22)) + (l*2^22 + (2^22 + 2^22)) ≤ 2^40 := by omega

def both {l : ℕ} (a : Layout n) (sz : a.size = r) (ctx one two three : Digest)
    (b : Layout l) (sk : b.size = 26*g+13) (four five : Digest) (total : n+l+5 ≤ 2^18) :
    Probe (Rotation prof r × Switch prof g) (2^40) :=
  ((rotation prof a sz ctx one two three).pair (switching prof b sk four five)).weaken (limit total)

variable {prof} (m : Main prof r) (v : Key prof g)

def packets (size : r ≤ 138*1024+192) (small : g ≤ 1024) :
    Probe (Rotation prof r × Switch prof g) (2^40) :=
  both prof m.source.layout m.source.size m.inner m.tail.first.tree.root m.tail.second.tree.root
    m.tail.third.tree.root v.source.layout v.source.size v.tail.first.tree.root
      v.tail.second.tree.root (HayateDeclarations.capacity m v size small)

end
end FormalProof4FHE.HasteBoots.HayateReadout
