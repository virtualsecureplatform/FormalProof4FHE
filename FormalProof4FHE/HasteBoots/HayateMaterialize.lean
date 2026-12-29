module
public import FormalProof4FHE.HasteBoots.HayateDomain
public import VCVio.CryptoFoundations.MerkleTree.Addressed.NatIndexed.QueryBound

@[expose] public section
/-!
# Building the tree and the paths of an honest commitment

VCVio's addressed perfect-tree builder visits each leaf and
each internal node once. The opening uses the digests stored by
that traversal. It makes no additional hash calls.
-/
namespace FormalProof4FHE.HasteBoots.HayateMaterialize

open InputIndexedOracle (Input)
open NativeRootMessage (Digest)
open WhirMultiProof (Pair node child)
open HayateLeaves (Codec)
open HayateDomain (Placement)
open HayateChain (Path Follows present)
open HayateExpansion (parse)
open HayateDatabase (cache atKey)
open BinaryTree PerfectMerkleTree
open OracleSpec OracleComp
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 22000

abbrev Tree (h : ℕ) := FullData Digest (Skeleton.perfect h)

def sides {h : ℕ} (t : Tree (h+1)) : Pair :=
  (t.leftSubtree.getRootValue,t.rightSubtree.getRootValue)

def below {h : ℕ} (t : Tree (h+1)) (j : ℕ) : Tree h :=
  if j%2 = 0 then t.leftSubtree else t.rightSubtree

theorem direction {h : ℕ} (t : Tree (h+1)) (j : ℕ) :
    child (sides t) j = (below t j).getRootValue := by
  unfold below child
  split <;> rfl

variable {X P : Type} {e : Codec P} {enc : X ↪ Input} {b : ℕ}
    (p : Placement e b enc) (m : Fin (2^b) → P)

def atLeaf (j : ℕ) := p.key (e.encode j (m ⟨j%(2^b),Nat.mod_lt _ (by positivity)⟩))

def atParent (h j : ℕ) (l r : Digest) := p.key (node h j (l,r))

def log (i : Fin (2^b)) : (h : ℕ) → Tree h → Path X (h+1)
  | 0,t => ⟨[(atLeaf p m i.val,t.getRootValue)],le_rfl⟩
  | h+1,t =>
    let sub := log i h (below t (i.val/2^h))
    ⟨(p.key (node (h+1) (i.val/2^(h+1)) (sides t)),t.getRootValue)::sub.list,
      Nat.succ_le_succ sub.limit⟩

variable (H : X → Digest)

def full (h j : ℕ) :=
  tree (fun i => H (atLeaf p m i)) (fun l i u v => H (atParent p l i u v)) h j

theorem down (h i : ℕ) :
    below (full p m H (h+1) (i/2^(h+1))) (i/2^h) = full p m H h (i/2^h) := by
  have loc : i/2^(h+1) = i/2^h/2 := by rw [pow_succ,Nat.div_div_eq_div_mul]
  rw [below,loc]
  split
  · change full p m H h (2 * (i / 2^h / 2)) = _
    rw [show 2 * (i / 2^h / 2) = i / 2^h by omega]
  change full p m H h (2 * (i / 2^h / 2) + 1) = _
  rw [show 2 * (i / 2^h / 2) + 1 = i / 2^h by omega]

theorem valid (i : Fin (2^b)) (h : ℕ) (hh : h ≤ b) :
    let t := full p m H h (i.val/2^h)
    Follows (parse enc e) (h,i.val) t.getRootValue (m i) (log p m i h t).list ∧
      present enc (cache enc (fun x => some (H x))) (log p m i h t).list := by
  induction h with
  | zero =>
    dsimp only
    rw [log,pow_zero,Nat.div_one]
    have key : enc (atLeaf p m i.val) = e.encode i.val (m i) := by
      rw [atLeaf]
      simp only [Nat.mod_eq_of_lt i.isLt,Fin.eta]
      exact p.leaf _ _
    refine ⟨.leaf _ (HayateExpansion.leaf _ _ key),?_⟩
    intro z hz
    rw [List.mem_singleton] at hz
    subst z
    exact atKey _ _ _
  | succ h ih =>
    dsimp only
    rw [log]
    let t := full p m H (h+1) (i.val/2^(h+1))
    have recur := ih (by omega)
    have eq := down p m H h i.val
    refine ⟨.node _ (HayateExpansion.branch enc e (p.branch i hh (sides t))) ?_,?_⟩
    · rw [direction,eq]
      exact recur.1
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact atKey _ _ _
    rw [eq] at hz
    exact recur.2 z hz

def ask (x : X) : OracleComp (X →ₒ Digest) Digest :=
  liftM ((X →ₒ Digest).query x)

def build : OracleComp (X →ₒ Digest) (Tree b) :=
  treeM (fun i => ask (atLeaf p m i)) (fun h j l r => ask (atParent p h j l r)) b 0

theorem fixed : evalWithAnswerFn (QueryImpl.ofFn H) (build p m) = full p m H b 0 := by
  unfold build evalWithAnswerFn
  rw [simulateQ_treeM]
  rfl

theorem cost : IsTotalQueryBound (build p m) (2^b + (2^b-1)) := by
  have one (x : X) : IsTotalQueryBound (ask x) 1 :=
    (isQueryBound_query_iff _ _ _ _).mpr (by decide)
  simpa only [build,Nat.mul_one] using isTotalQueryBound_treeM
    (fun i => ask (atLeaf p m i)) (fun h j l r => ask (atParent p h j l r)) 1 1 b 0
    (fun _ => one _) (fun _ _ _ _ => one _)

end
end FormalProof4FHE.HasteBoots.HayateMaterialize
