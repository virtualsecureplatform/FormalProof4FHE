module
public import FormalProof4FHE.HasteBoots.WhirHonestBranchTree

@[expose] public section
/-! Unconditional preparation coverage from the finite continuation tree. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestTreeRisk
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirLookupRegistration (Setup)
open WhirGroundQueries (answer)
open WhirHonestAdaptiveVerifier (Selection)
open WhirHonestAdaptivePlan (value result)
open WhirHonestBranchTree (Cover tree)
open WhirHonestBranchRisk (failure project)
open WhirHonestWideOpening (price)
noncomputable section

variable {br ks : Setup} {index n m k : ℕ} [NeZero k] {X : Type}
    (pow18 : Bool) (pr ctx : Digest) (q b : ℕ) (pre : Program X)
    (choose : X → Selection br ks index n m k)

def size := (tree (project pre choose)).size

theorem bound (hq : q ≤ 2^128) :
    law {w | failure pow18 pr ctx q b pre choose w} ≤
      (size pre choose : ENNReal) * price pow18 q b n := by
  let p := project pre choose
  let t := tree p
  have bound := WhirHonestClaimBudget.family pow18 pr ctx q b
    (fun i : Fin t.size => t.code i.val) (fun _ => id) (fun i => t.safe i.val) hq
  rw [Fintype.card_fin] at bound
  refine (measure_mono ?_).trans bound
  rintro w ⟨short,hit⟩
  obtain ⟨i,lt,eq,len⟩ := t.replay w
  have same : answer p w = choose (answer pre w) := by
    change value (project pre choose) w = _
    rw [project,result]
    rfl
  refine ⟨⟨i,lt⟩,?_⟩
  dsimp only [id]
  rw [eq,same,len]
  exact ⟨short,hit⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestTreeRisk
