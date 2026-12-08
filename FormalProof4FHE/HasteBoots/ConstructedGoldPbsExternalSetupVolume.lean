module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSetupLaw
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsSetupInputLengths
public import FormalProof4FHE.HasteBoots.ClosedByteMachineRootBudget
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSetup
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsSetupInputLengths (tree_input_bound column_words context_bytes profile_bytes)
open NativeParentLedgerPools (inputOf)
open NativeTranscript (Observation)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World)
open OracleProgram (Program run bind)
noncomputable section

private def Bounded (log : List Observation) : Prop := ∀ o ∈ log, (inputOf o).length ≤ 73760

private theorem append_bounded {xs ys : List Observation} (x : Bounded xs) (y : Bounded ys) : Bounded (xs++ys) := by
  intro o h
  exact (List.mem_append.mp h).elim (x o) (y o)

private theorem root_bounded {h : ℕ} (payload : Fin (2^h) → NativeLookupRequestWire.Row) (w : World)
    (words : ∀ i, (payload i).val.length ≤ 8192) : Bounded (run (rootProgram payload) w).run.2 := by
  rw [root_run]
  intro o member
  obtain ⟨q,inside,rfl⟩ := List.mem_map.mp member
  apply tree_input_bound (ConstructedGoldPbsSetup.leaves payload) (ConstructedGoldPbsSetup.labels w payload) _ q inside
  intro i
  simpa only [ConstructedGoldPbsSetup.leaves,BinaryTree.LeafData.get_ofFun] using words ((BinaryTree.SkeletonLeafIndex.perfectEquiv h).symm i)

private theorem roots_bounded (n : ℕ) (f : Fin n → Program Digest) (w : World)
    (each : ∀ i, Bounded (run (f i) w).run.2) : Bounded (run (roots n f) w).run.2 := by
  induction n with
  | zero => exact fun _ h => (List.not_mem_nil h).elim
  | succ n ih =>
    simp only [roots,OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    exact append_bounded (each 0) (ih (fun i => f i.succ) (fun i => each i.succ))

theorem setup_input_bound {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (w : World) :
    ∀ entry ∈ (run (setup ctx key decode) w).run.2, (inputOf entry).length ≤ 73760 := by
  let psi := ConstructedGoldPbsIncrementSplit.nttRoot ctx.runtime.tables
  have blind (i : Fin 16) : Bounded (run (blindFamily ctx.bundle psi key i) w).run.2 := by
    apply root_bounded
    intro col
    rw [ConstructedGoldPbsSetupExists.encodedPayload_length]
    exact column_words ctx.bundle .coefficients (Or.inl rfl)
  have switched (i : Fin 13) : Bounded (run (switchRoot ctx.bundle psi (key.switching i)) w).run.2 := by
    apply root_bounded
    intro col
    rw [ConstructedGoldPbsSetupExists.encodedPayload_length]
    exact column_words ctx.bundle .finalCoefficients (Or.inr rfl)
  change Bounded _
  simp only [setup,keyRoots,OracleProgram.run_bind,ObservationReplay.run_bind,NativeGoldProfileParent.identifier_exact,
    run,ObservationReplay.hash,WriterT.run_mk,CanonicalTranscriptSampler.run_pure,List.append_nil]
  apply append_bounded (append_bounded (roots_bounded _ _ w blind) (roots_bounded _ _ w switched))
  intro o h
  simp only [List.singleton_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · exact (profile_bytes _).trans (by decide)
  · exact (context_bytes _ .coefficients).trans (by decide)
  · exact (context_bytes _ .finalCoefficients).trans (by decide)

private theorem input_work_bound (log : List Observation) (bounds : Bounded log) :
    ClosedByteMachineRootBudget.inputWork log ≤ log.length * 73760 := by
  induction log with
  | nil => exact Nat.le_refl _
  | cons head rest ih =>
    have first := bounds head List.mem_cons_self
    have later := ih (fun item h => bounds item (List.mem_cons_of_mem _ h))
    change (inputOf head).length + ClosedByteMachineRootBudget.inputWork rest ≤ (rest.length+1)*73760
    omega

/-- Honest preprocessing volume includes repeated inputs, internal nodes, the
profile identifier, and both context digests. The bound holds in every world. -/
theorem setup_volume {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (w : World) :
    let log := (run (setup ctx key decode) w).run.2
    log.length + ClosedByteMachineRootBudget.inputWork log ≤ 17190*73761 := by
  intro log
  have count : log.length = 17190 := setup_count ctx key decode w
  have bytes := input_work_bound log (setup_input_bound ctx key decode w)
  omega

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSetup
