module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalDeployment
public import FormalProof4FHE.HasteBoots.NativeIndexFirstReadLaw
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSetup
open ConstructedGoldClassicalStandardEntry (Context)
open OracleProgram (Program run bind)
open InputIndexedOracle (World Input Byte law)
open NativeRootMessage (Digest)
open CausalStreamExposure (seen touches)
open MeasureTheory ProbabilityTheory
noncomputable section

private def Unseen {A : Type} (p : Program A) : Prop :=
  ∀ w input, seen (run p w).run.2 input = false

private theorem pure_unseen {A : Type} (x : A) : Unseen (.pure x) := fun _ _ => rfl

private theorem bind_unseen {A B : Type} {p : Program A} {k : A → Program B}
    (hp : Unseen p) (hk : ∀ v, Unseen (k v)) : Unseen (bind p k) := by
  intro w input
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind,seen,List.any_append]
  change (seen (run p w).run.2 input || seen (run (k (run p w).run.1) w).run.2 input) = false
  rw [hp,hk]
  rfl

private theorem hash_unseen {A : Type} (key : Input) {k : Digest → Program A}
    (hk : ∀ v, Unseen (k v)) : Unseen (.hash key k) := by
  intro w input
  exact hk _ w input

private theorem root_unseen {h : ℕ} (payload : Fin (2^h) → NativeLookupRequestWire.Row) :
    Unseen (rootProgram payload) := by
  intro w input
  rw [root_run]
  simp [ConstructedGoldPbsSetup.observations,seen,touches]

private theorem roots_unseen (n : ℕ) (f : Fin n → Program Digest) (hf : ∀ i, Unseen (f i)) :
    Unseen (roots n f) := by
  induction n with
  | zero => exact pure_unseen _
  | succ n ih => exact bind_unseen (hf 0) (fun _ => bind_unseen
      (ih (fun j => f j.succ) (fun j => hf j.succ)) (fun _ => pure_unseen _))

theorem setup_stream_unseen {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M))
    (w : World) (input : Input) : seen (run (setup ctx key decode) w).run.2 input = false := by
  apply (show Unseen (setup ctx key decode) from ?_) w input
  apply bind_unseen
  · apply bind_unseen (roots_unseen _ _ (fun _ => root_unseen _))
    exact fun _ => bind_unseen (roots_unseen _ _ (fun _ => root_unseen _)) (fun _ => pure_unseen _)
  · exact fun _ => bind_unseen (hash_unseen _ (fun _ => pure_unseen _)) (fun _ =>
      hash_unseen _ (fun _ => hash_unseen _ (fun _ => pure_unseen _)))

/-- Even after fixing the entire trusted setup execution, every finite SHAKE
slice has its original uniform law. The input may be chosen from this fiber. -/
theorem setup_shake_uniform {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M))
    (w : World) (input : Input) (offset count : ℕ) :
    let p := run (setup ctx key decode)
    (law[|{other | (p other).run = (p w).run}]).map (fun other => InputIndexedOracle.block other input offset count) =
      uniformOn (Set.univ : Set (Fin count → Byte)) := by
  intro p
  rw [ObservationReplay.fiber_eq_assignment (OracleProgram.run_replay _) w]
  apply CachedOracleResponse.fresh_response _ _ (CachedOracleResponse.shakeCoordinates input offset count)
    (CachedOracleResponse.shake_distinct input offset count)
  intro i
  exact CausalStreamExposure.unseen_coordinates _ _ (setup_stream_unseen ctx key decode w input) (offset+i.val)

private theorem root_count {h : ℕ} (payload : Fin (2^h) → NativeLookupRequestWire.Row) (w : World) :
    (run (rootProgram payload) w).run.2.length = 2*2^h-1 := by
  rw [root_run]
  simp only [ConstructedGoldPbsSetup.observations,List.length_map]
  have count := HonestMerkleTranscript.query_count NativeGoldColumnAuthentication.encoding
    (ConstructedGoldPbsSetup.leaves payload) (ConstructedGoldPbsSetup.labels w payload)
  rw [BinaryTree.Skeleton.leafCount_perfect] at count
  omega

private theorem roots_count (n : ℕ) (f : Fin n → Program Digest) (w : World) (cost : ℕ)
    (each : ∀ i, (run (f i) w).run.2.length = cost) : (run (roots n f) w).run.2.length = n*cost := by
  induction n with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih =>
    simp only [roots,OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,
      List.append_nil,List.length_append,each,ih (fun i => f i.succ) (fun i => each i.succ),Nat.succ_mul]
    omega

theorem setup_count {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (w : World) :
    (run (setup ctx key decode) w).run.2.length = 17190 := by
  let psi := ConstructedGoldPbsIncrementSplit.nttRoot ctx.runtime.tables
  have height (stage : ClassicalGoldRoleBundle.Stage) :
      NativeGoldBlockCode.logSize (ClassicalGoldRoleBundle.parameters ctx.bundle stage).code =
        NativeBrakedownCalibration.height .goldilocks (ConstructedGoldArithmeticCalibration.role stage) :=
    (ClassicalGoldRoleBundle.target ctx.bundle (ClassicalGoldRoleBundle.roleIndex stage)).compatible.height
  have blind (i : Fin 16) : (run (blindFamily ctx.bundle psi key i) w).run.2.length = 1023 := by
    unfold blindFamily blindRoot
    rw [root_count,height]
    decide +kernel
  have switched (i : Fin 13) : (run (switchRoot ctx.bundle psi (key.switching i)) w).run.2.length = 63 := by
    unfold switchRoot
    rw [root_count,height]
    decide +kernel
  simp only [setup,keyRoots,OracleProgram.run_bind,ObservationReplay.run_bind,NativeGoldProfileParent.identifier_exact,
    run,ObservationReplay.hash,WriterT.run_mk,CanonicalTranscriptSampler.run_pure,List.append_nil,List.length_append]
  rw [roots_count _ _ w 1023 blind,roots_count _ _ w 63 switched]
  rfl

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSetup
