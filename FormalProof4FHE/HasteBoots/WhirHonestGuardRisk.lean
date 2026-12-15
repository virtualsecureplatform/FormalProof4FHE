module
public import FormalProof4FHE.HasteBoots.WhirHonestPaddingRisk
public import FormalProof4FHE.HasteBoots.WhirPrefixCongruence

@[expose] public section
/-! One pool covers both branches, even when their observed streams
overlap. The recipe and seeds may vary inside the covered event. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestGuardRisk
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirSharedMachine (history)
open WhirHonestPaddingRisk (bad branch)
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

def pool : Pool := candidates (left u) ∪ candidates (right u)

variable {S A : Type} (step : S → OracleMachine.Command S A) (start : S)
    (pr : Digest) (q attempts : ℕ) (cover : Pool)
    {fuel : ℕ} {a : Memory} {h : Fields i k} {v : Fin 4 → Digest}
    {b : Chain s n m} {d : Chain t n m} {w : World} {obs : List Observation} {out : Pair s t n m}

theorem retained (outside : w ∉ bad step start pr q attempts cover)
    (sub : pool u ⊆ cover)
    (run : Run w (generate pr fuel attempts a u h v b d) out obs)
    (seen : obs.Sublist (history step q start w).2) :
    Run w (checked pr fuel attempts a u h v b d) out obs := by
  refine (exact_run _ _ _ _ _ _ _ _ _ out).mpr ⟨run,?_⟩
  obtain ⟨⟨c,x⟩,ls,_,br,rest,rfl⟩ := parts run
  obtain ⟨⟨e,y⟩,rs,_,ks,ret,rfl⟩ := parts rest
  obtain ⟨rfl,rfl⟩ := done ret
  rw [List.append_nil] at seen
  have leftOK := accepted _ _ _ _ _ _ _ _ _ _ br
  have rightOK := accepted _ _ _ _ _ _ _ _ _ _ ks
  refine ⟨(criterion c a (left u) u.flags.left leftOK).mpr ?_,
    (criterion e a (right u) u.flags.right rightOK).mpr ?_⟩
  · exact branch step start pr q attempts cover (left u) outside
      (fun _ mem => sub (Finset.mem_union_left _ mem)) br
      ((List.sublist_append_left ls rs).trans seen)
  · exact branch step start pr q attempts cover (right u) outside
      (fun _ mem => sub (Finset.mem_union_right _ mem)) ks
      ((List.sublist_append_right ls rs).trans seen)

def rejection (fuel : ℕ) (a : Memory) (h : Fields i k) (v : Fin 4 → Digest)
    (b : Chain s n m) (d : Chain t n m) : Set World :=
  {world | ∃ out log, List.length log ≤ q ∧
    Run world (generate pr fuel attempts a u h v b d) out log ∧
    ¬ Run world (checked pr fuel attempts a u h v b d) out log}

theorem bound (fuel : ℕ) (a : Memory) (h : Fields i k) (v : Fin 4 → Digest)
    (b : Chain s n m) (d : Chain t n m) :
    law (rejection u pr q attempts fuel a h v b d) ≤ risk q attempts (pool u).card := by
  let prog := generate pr fuel attempts a u h v b d
  refine (measure_mono ?_).trans
    (WhirHonestPaddingRisk.bound OracleProgramMachine.step prog pr q attempts (pool u))
  rintro world ⟨out,log,le,run,no⟩
  by_contra outside
  apply no
  apply retained u OracleProgramMachine.step prog pr q attempts (pool u) outside
    (Finset.Subset.refl _) run
  have eq : (history OracleProgramMachine.step q prog world).2 = log := by
    unfold history
    rw [OracleProgramMachine.take_run,
      (WhirPrefixCongruence.prefix_data prog (WhirSharedMachine.shared world) q).1,
      show (OracleProgram.run prog (WhirSharedMachine.shared world)).run.2 = log
        from congrArg Prod.snd run,List.take_of_length_le le]
  exact eq.symm ▸ List.Sublist.refl log

end
end FormalProof4FHE.HasteBoots.WhirHonestGuardRisk
