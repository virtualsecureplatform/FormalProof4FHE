module
public import FormalProof4FHE.HasteBoots.WhirHonestQueryState
public import FormalProof4FHE.HasteBoots.WhirHonestNonceSampler
public import FormalProof4FHE.HasteBoots.WhirHonestNonceRoots

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestNonceState
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirHonestNonceScope (Guarded Separated pair logged untouched)
open WhirHonestQueryState (State collectState)
open WhirHonestQueryPhases (record initial trace capture)
open WhirHonestFixedSampling (Task)
open WhirJointQueries (Seed Nonce powInput)
open WhirLifetimeSearch (path)
open WhirMerkleCache (keys)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

private theorem sampled (j : WhirHonestQuerySchedule.Job u) :
    Guarded (WhirHonestQuerySchedule.stage u j) := by
  unfold WhirHonestQuerySchedule.stage WhirHonestPackageRun.sample
  exact WhirHonestNonceSampler.package _ _ _ _

private theorem produced (a : Task u) :
    Guarded (trace u recipes space a) := by
  unfold trace capture
  apply pair
  · apply logged
    unfold WhirHonestJointHistory.produce
    exact WhirHonestNonceSampler.producer _ _ _ _ _ _ _ _ _
  · exact fun _ => logged (sampled u _)

theorem guarded : Guarded (collectState u recipes space aux l fields) := by
  unfold collectState
  apply pair
  · unfold record
    apply pair
    · unfold initial WhirHonestRootSchedule.pick
      exact WhirHonestNonceRoots.initial _ _ _ _
    · exact fun _ => produced u recipes space _
  · intro t
    unfold WhirHonestQueryState.commit
    exact WhirHonestNonceRoots.schedule _ _ _ _ _ _

theorem domains : Separated (collectState u recipes space aux l fields) :=
  WhirHonestNonceScope.trials (guarded u recipes space aux l fields)

theorem scalarFresh (w : World) (pr : Digest) (tag pre : Input) (h : pre.head? = some 0)
    (label : tag = WhirSharedSumcheck.alphaTag ∨ tag = WhirSharedSumcheck.gammaTag) :
    WhirRowSearch.streamKey pr tag pre ∉ keys (path (collectState u recipes space aux l fields) w) :=
  WhirHonestNonceScope.scalarFresh (guarded u recipes space aux l fields) w pr tag pre h label

theorem separated : WhirHonestNonceScope.Safe (collectState u recipes space aux l fields) :=
  WhirHonestNonceScope.safe (domains u recipes space aux l fields)

theorem fresh (w : World) (s : Seed) (len : s.1.length = 32) (n : Nonce) :
    powInput s n ∉ keys (path (collectState u recipes space aux l fields) w) :=
  untouched (separated u recipes space aux l fields) w s len n

end
end FormalProof4FHE.HasteBoots.WhirHonestNonceState
