module
public import FormalProof4FHE.HasteBoots.WhirHonestSampleCompletion
public import FormalProof4FHE.HasteBoots.WhirHonestProducerProgress
public import FormalProof4FHE.HasteBoots.WhirHonestFirstGuard

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestProducerRisk
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirSharedMachine (history)
open WhirHonestSampleCompletion (exceptionSet charge)
open WhirHonestFirstTry (Includes Clear)
open WhirHonestProgress (Enough run_of)
open WhirHonestFirstGuard (branch)
open WhirLookupLayout (rows)
open WhirHonestScalarLoss (loss)
open Finset
open WhirHonestPaddingCandidates (Pool candidates)
open WhirHonestRetryRisk (risk)
open WhirLookupRegistration (Setup)
open WhirHonestCommitPlan (Fields)
open WhirHonestPackageSampler (Recipe left right)
open WhirHonestProducerPair (generate output)
open WhirHonestGuardedProducer (checked exact_run)
open WhirHonestDenominatorPair (Pair accepted)
open WhirHonestDenominators (criterion)
open WhirHonestLoop (Run parts done)
open WhirGkrLayout (Chain)
open WhirDeltaExecution (Built)
open WhirOtp (Memory)
open WhirStageReader (Spec)
open scoped Classical
noncomputable section

variable {s t : Setup} {n m k i pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (u : Recipe l z s t n m k)

def tables (cfg : Setup) : Pool :=
  univ.biUnion fun g => univ.image (rows cfg.keys g).data

def pool : Pool := insert [] ((tables s ∪ tables t) ∪ WhirHonestGuardRisk.pool u)

theorem included (cfg : Setup) : Includes (tables cfg) (rows cfg.keys) := by
  intro g j
  exact mem_biUnion.mpr ⟨g,mem_univ _,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩

variable {S A : Type} (step : S → OracleMachine.Command S A) (start : S)
    (pr : Digest) (q attempts fuel : ℕ) (cover : Pool)
    (a : Memory) (h : Fields i k) (v : Fin 4 → Digest)
    (b : Chain s n m) (d : Chain t n m) {w : World}

theorem success (positive : 0 < fuel) (tries : 0 < attempts)
    (outside : w ∉ exceptionSet step start q cover pr 1 fuel)
    (sub : pool u ⊆ cover)
    (logged : (OracleProgram.run (generate pr fuel attempts a u h v b d)
      (WhirSharedMachine.shared w)).run.2.Sublist (history step q start w).2) :
    ∃ out obs, Run w (checked pr fuel attempts a u h v b d) out obs ∧
      obs.Sublist (history step q start w).2 := by
  have enough : Enough pr fuel w (history step q start w).2 :=
    fun tag pre seen fail => outside (.inr ⟨tag,pre,seen,fail⟩)
  have clear : Clear cover pr w (history step q start w).2 :=
    fun y z pair hit => outside (.inl ⟨y,z,pair,hit⟩)
  have zero : [] ∈ cover := sub (mem_insert_self _ _)
  have tbl : tables s ∪ tables t ⊆ cover :=
    fun _ hv => sub (mem_insert_of_mem (mem_union_left _ hv))
  have bl : Includes cover (rows s.keys) := fun g j =>
    tbl (mem_union_left _ (included s g j))
  have dr : Includes cover (rows t.keys) := fun g j =>
    tbl (mem_union_right _ (included t g j))
  have pad : WhirHonestGuardRisk.pool u ⊆ cover :=
    fun _ hv => sub (mem_insert_of_mem (mem_union_right _ hv))
  obtain ⟨out,obs,run,seen⟩ := run_of
    (WhirHonestProducerProgress.both positive enough tries zero clear bl dr a u h v b d) logged
  refine ⟨out,obs,?_,seen⟩
  refine (exact_run _ _ _ _ _ _ _ _ _ out).mpr ⟨run,?_⟩
  obtain ⟨⟨c,x⟩,ls,_,br,rest,rfl⟩ := parts run
  obtain ⟨⟨e,y⟩,rs,_,ks,ret,rfl⟩ := parts rest
  obtain ⟨rfl,rfl⟩ := done ret
  rw [List.append_nil] at seen
  have leftOK := accepted _ _ _ _ _ _ _ _ _ _ br
  have rightOK := accepted _ _ _ _ _ _ _ _ _ _ ks
  refine ⟨(criterion c a (left u) u.flags.left leftOK).mpr ?_,
    (criterion e a (right u) u.flags.right rightOK).mpr ?_⟩
  · exact branch zero clear (left u) bl
      (fun _ mem => pad (Finset.mem_union_left _ mem)) br
      ((List.sublist_append_left ls rs).trans seen)
  · exact branch zero clear (right u) dr
      (fun _ mem => pad (Finset.mem_union_right _ mem)) ks
      ((List.sublist_append_right ls rs).trans seen)

theorem bounded (positive : 0 < fuel) (tries : 0 < attempts) :
    law {world | (OracleProgram.run (generate pr fuel attempts a u h v b d)
      (WhirSharedMachine.shared world)).run.2.length ≤ q ∧
      ¬ ∃ out obs, Run world (checked pr fuel attempts a u h v b d) out obs} ≤
      risk q 1 (pool u).card + (q : ENNReal) * loss fuel := by
  let prog := generate pr fuel attempts a u h v b d
  refine (measure_mono ?_).trans (charge OracleProgramMachine.step prog q (pool u) pr 1 fuel)
  rintro world ⟨le,no⟩
  by_contra outside
  have logged : (OracleProgram.run prog (WhirSharedMachine.shared world)).run.2.Sublist
      (history OracleProgramMachine.step q prog world).2 := by
    unfold history
    rw [OracleProgramMachine.take_run,
      (WhirPrefixCongruence.prefix_data prog (WhirSharedMachine.shared world) q).1,
      List.take_of_length_le le]
  obtain ⟨out,obs,ok,_⟩ := success u OracleProgramMachine.step prog pr q attempts fuel (pool u)
    a h v b d positive tries outside (Finset.Subset.refl _) logged
  exact no ⟨out,obs,ok⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestProducerRisk
