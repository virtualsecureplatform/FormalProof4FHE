module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveScalar
public import FormalProof4FHE.HasteBoots.WhirStageTrial

@[expose] public section
/-! Charge a selected stage plan once on the joint machine. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestAdaptiveStage
open WhirStageTrial (Plan Clean cost source)
open WhirGroundQueries (answer)
open WhirLifetimeSearch (path)
open WhirMerkleCache (keys)
open WhirRowSearch (streamKey)
open WhirGoldFour (K)
open WhirDeltaParent (Parent Observed child)
open WhirCacheAgreement (Commitments All oldAt)
open WhirSharedMachine (shared history)
open WhirMerkleCache (cache)
open WhirMultiProof (Cache)
open WhirBatchBridge (Data Mask packet)
open WhirPriorScalars (Request View Ready)
open WhirEtaBase (Extraction)
open WhirOodBinding (Config)
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript MeasureTheory Finset
open WhirOtp (Memory)
open WhirJointWeights (Forms)
open WhirJointBatch (main)
open WhirLiftCache (Groups words)
open WhirJointWeights.Simultaneous (bad)
open WhirGkrMemory (Source reader)
open WhirGamma (completed)
open scoped Classical
noncomputable section

variable {g r h a : ℕ} {S R : Type}


variable {X : Type} (pick : OracleProgram.Program X)
    (groups : Parent → Groups g r) (choose : X → Plan r h)
variable (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (pr ctx : Digest) (index : ℕ) (cfg : Config 15 2 13 106 a)


def Fresh (label : Input) (u : World) :=
  ∀ pre : Input, pre.head? = some 0 → streamKey pr label pre ∉ keys (path pick u)

theorem protect (tag : Input) :
    ∃ exc : Set World, law exc ≤ cost q g r h ∧
      ∀ u ∉ exc, (path pick u).length ≤ q → Fresh pick pr tag u →
        Clean groups (choose (answer pick u)) step start q pr ctx index cfg tag u := by
  obtain ⟨x,sx,hx⟩ := WhirGkrMemory.protect step start q pr tag ctx index
  obtain ⟨y,sy,hy⟩ := WhirLiftFreeze.freeze step start q pr groups index 19 1
  obtain ⟨z,sz,hz⟩ := WhirHonestAdaptiveScalar.readerTrials pick q step start pr tag
    (fun v => reader step start q pr tag ctx index cfg (source groups (choose v)))
  refine ⟨(x ∪ y) ∪ z,(measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add sx sy)) sz),?_⟩
  intro u out le fresh p len obs pre post gamma pref done v ready c late data beta mask domain root held e old
  let plan := choose (answer pick u)
  have front : pre.head? = some 0 := by
    obtain ⟨tail,eq⟩ := pref
    obtain ⟨rest,hdr⟩ := WhirDeltaParent.child_header pr p u
    rw [← eq,hdr]
    rfl
  have frozen := hy u (fun f => out (.inl (.inr f))) p len obs tag pre pref
  let test := (source groups plan).decode p old pre v 0 (e.base 0)
  have matched : WhirGkrMemory.Matches step start q pr tag p u (source groups plan)
      pre (e.base 0) test := by
    obtain ⟨N,stable⟩ := WhirPriorScalars.stable pr pre (plan.prior pre) u v ready
    refine ⟨N,fun f hf => ⟨0,?_⟩⟩
    change (source groups plan).decode p old pre
      (WhirPriorScalars.scan pr f pre (plan.prior pre) u).run.1 0 (e.base 0) = test
    rw [stable f hf]
  have listed := WhirGkrMemory.listed step start q pr tag p u ctx index cfg (source groups plan)
    (hx u (fun f => out (.inl (.inl f)))) len obs pref done domain root held e matched
  have safe := hz u (fun f => out (.inr f)) le pre post gamma (fresh pre front) done _
    (WhirGkrTrials.listed _ _ _ _ _ listed)
  rw [← frozen]
  exact safe

end
end FormalProof4FHE.HasteBoots.WhirHonestAdaptiveStage
