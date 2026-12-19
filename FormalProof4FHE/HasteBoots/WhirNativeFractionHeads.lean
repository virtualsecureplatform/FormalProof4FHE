module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionIssued
public import FormalProof4FHE.HasteBoots.WhirHonestNativeSelect

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionHeads

open InputIndexedOracle (Input World)
open NativeRootMessage (Digest)
open WhirHonestFourRoots (Roots)
open WhirHonestPhaseReplay (Log)
open WhirHonestLoop (Run parts done)
open WhirHonestNativeAnchor (heads head fromLog)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirOtp (Memory)
open WhirDeltaExecution (Built)
open WhirHonestPackageSampler (Recipe left right)
open WhirHonestCommitPlan (Fields context)
open WhirHonestProducerPair (generate)
open WhirStageReader (Spec)
open WhirHonestChainWriter (write)
open WhirSharedMachine (shared)
noncomputable section
variable {s t : Setup} {n m i k pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (pr : Digest) (a : Memory) (u : Recipe l z s t n m k) (h : Fields i k) (rs : Roots)
    (b : Chain s n m) (d : Chain t n m)
    {w : World} {x : Chain s n m} {y : Chain t n m} {o p : Built} {log : Log}

/-- The tape used to install both stage headers returns exactly the
input that passed through the table and top requests in each branch. -/
theorem exactHeads
    (run : Run w (generate pr 9 1 a u h rs b d) ((x,o),(y,p)) log) :
    heads pr 9 1 a u h rs x y log =
      (head pr 9 1 (context h rs h.br (rs 1)) w (write x a (left u) u.flags.left),
       head pr 9 1 (context h rs h.ks (rs 2)) w (write y a (right u) u.flags.right)) := by
  have truth := (OracleProgram.run_replay (generate pr 9 1 a u h rs b d)).truthful (shared w)
  have eq := congrArg Prod.snd run
  change _ = log at eq
  rw [eq] at truth
  unfold generate at run
  obtain ⟨i0,ls,_,leftRun,more,rfl⟩ := parts run
  obtain ⟨i1,rs,_,rightRun,ret,rfl⟩ := parts more
  obtain ⟨pair,rfl⟩ := done ret
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
  simp only [List.append_nil] at truth ⊢
  exact congrArg₂ Prod.mk
    (fromLog _ _ _ _ _ _ _ _ _ _ _ leftRun _ truth (List.sublist_append_left _ _))
    (fromLog _ _ _ _ _ _ _ _ _ _ _ rightRun _ truth (List.sublist_append_right _ _))

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionHeads
