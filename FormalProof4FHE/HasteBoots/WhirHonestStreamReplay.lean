module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamHistory

@[expose] public section
/-! The single configuration recovered by a packed replay leaves no omitted completions. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamReplay
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirLookupRegistration (Setup)
open WhirGroundQueries (answer)
open WhirHonestAdaptiveVerifier (Selection)
open WhirHonestAdaptivePlan (cost value result)
open WhirHonestNonceScope (Guarded)
open WhirHonestViewRisk (failure)
open WhirHonestLiveOptimum (best risk anyPolicy)
open WhirHonestLiveTrace (residual)
open WhirHonestStreamCache (packed guarded exactReplay)
open WhirHonestWideOpening (price)
open WhirHonestBranchRisk (project)
open scoped Classical
noncomputable section

variable {br ks : Setup} {index n m k : ℕ} [NeZero k] {X : Type}
    (pow18 : Bool) (pr ctx : Digest) (q b : ℕ) (pre : Program X)
    (choose : X → Selection br ks index n m k)

omit [NeZero k] in
theorem selected (w : World) : answer (project pre choose) w = choose (answer pre w) := by
  change value (project pre choose) w = _
  rw [project,result]
  rfl

theorem empty (guard : Guarded pre) (room : ∀ w, cost (packed pre) w + b ≤ q) :
    residual pow18 pr ctx q b (project pre choose) (packed pre) (fun x => {choose x}) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro w ⟨⟨a,r,o,done⟩,no⟩
  apply no
  refine ⟨(Nat.add_le_add_left ((WhirPrefixCongruence.done b _).mp done).1 _).trans (room w),?_⟩
  rw [Finset.mem_singleton,selected,(exactReplay pre guard w).1]

theorem bound (guard : Guarded pre) (hq : q ≤ 2^128)
    (room : ∀ w, cost (packed pre) w + b ≤ q) :
    best pow18 pr ctx b (project pre choose) (packed pre) ≤ price pow18 q b n := by
  have h := anyPolicy pow18 pr ctx q b (project pre choose) (packed pre) hq 1
    (fun x => {choose x}) (by simp)
  rw [Nat.cast_one,one_mul,empty pow18 pr ctx q b pre choose guard room,measure_empty,add_zero] at h
  exact h

theorem claims (guard : Guarded pre) (hq : q ≤ 2^128)
    (room : ∀ w, cost (packed pre) w + b ≤ q) :
    law {w | failure pow18 pr ctx b (project pre choose) w} ≤ price pow18 q b n :=
  (risk pow18 pr ctx b (project pre choose) _ (guarded pre)).trans
    (bound pow18 pr ctx q b pre choose guard hq room)

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamReplay
