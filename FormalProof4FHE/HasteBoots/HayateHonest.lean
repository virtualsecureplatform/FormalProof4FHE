module
public import FormalProof4FHE.HasteBoots.HayateMaterialize
public import VCVio.CryptoFoundations.VectorCommitment.Completeness

@[expose] public section
/-!
# Honest commitment and perfect completeness for addressed paths

The commit algorithm gets a full vector. It hashes the native leaf
encodings and addressed nodes, stores paths, and returns the tree root.
All choices of the query subset are allowed, including the empty one.
-/
namespace FormalProof4FHE.HasteBoots.HayateHonest

open InputIndexedOracle (Input)
open NativeRootMessage (Digest)
open HayateLeaves (Codec)
open HayateDomain (Placement)
open HayatePathCheck (Proof Format opening)
open HayateMaterialize (Tree full log build fixed valid)
open HayateExpansion (format)
open OracleSpec OracleComp
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

variable {X P : Type} {e : Codec P} {enc : X ↪ Input} {b : ℕ}
    (p : Placement e b enc) (m : Fin (2^b) → P)

def store (t : Tree b) : Digest × Proof X (2^b) (b+1) :=
  (t.getRootValue, fun i => some (log p m i b t))

def run : OracleComp (X →ₒ Digest) (Digest × Proof X (2^b) (b+1)) := do
  let t ← build p m
  return store p m t

def commit : Format.Commit X P Digest (2^b) (b+1) :=
  fun v => liftComp (run p v) _

def scheme := (format enc e b).scheme (commit p)

theorem calls : IsTotalQueryBound (run p m) (2^b + (2^b-1)) := by
  simpa only [run,Nat.add_zero] using isTotalQueryBound_bind (HayateMaterialize.cost p m)
    (fun t => show IsTotalQueryBound (pure (store p m t) : OracleComp (X →ₒ Digest) _) 0 from trivial)

variable (H : X → Digest)

theorem result : evalWithAnswerFn (QueryImpl.ofFn H) (run p m) =
    store p m (full p m H b 0) := by
  rw [run,evalWithAnswerFn_bind,evalWithAnswerFn_pure,fixed]

theorem opens (Q : Finset (Fin (2^b))) :
    let z := store p m (full p m H b 0)
    (format enc e b).accepted z.1 (PartialVec.restrict m Q) (opening Q z.2)
      enc (fun x => some (H x)) := by
  intro z i
  by_cases hi : i ∈ Q
  · have h := valid p m H i b le_rfl
    rw [Nat.div_eq_of_lt i.isLt] at h
    exact Or.inr ⟨m i,log p m i b (full p m H b 0),by simp [hi],by simp [opening,hi,z,store],h⟩
  exact Or.inl ⟨by simp [hi],by simp [opening,hi]⟩

theorem complete : (scheme p).PerfectlyComplete := by
  intro f v Q z hz
  change z ∈ support (simulateQ (VectorCommitment.fixedOracleImpl f) (commit p v)) at hz
  rw [commit,VectorCommitment.simulateQ_fixedOracleImpl_liftComp,support_pure,
    Set.mem_singleton_iff,result] at hz
  subst z
  have pass := ((format enc e b).exact_check _ _ _ (commit p) enc _).mpr (opens p v f Q)
  rw [VectorCommitment.NonadaptiveCheck.checkOn_some] at pass
  exact pass

theorem all : (scheme p).toVectorCommitment.PerfectlyCompleteForAll :=
  (complete p).perfectlyCompleteForAll

end
end FormalProof4FHE.HasteBoots.HayateHonest
