module
public import FormalProof4FHE.HasteBoots.WhirHonestGuardedProducer

@[expose] public section
/-! Increasing only the reciprocal retry limit preserves the entire
observation log of each successful producer run. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestRetryExtension
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestLoop (Run parts)
open WhirForkExecution (Check next)
open WhirLookupRetry (retry challenges Rows)
open WhirLookupWeights (Table)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirOtp (Memory)
open WhirHonestPointers (Plan)
open WhirHonestChainWriter (Flags)
open WhirHonestBranchProducer (produce)
open WhirHonestCommitPlan (Fields)
open WhirHonestPackageSampler (Recipe)
open WhirStageReader (Spec)
open WhirHonestProducerPair (generate)
open WhirHonestGuardedProducer (checked exact_run)
noncomputable section

variable {A B : Type}

def Extends (p q : Check A) :=
  ∀ ⦃w x obs⦄, Run w p x obs → Run w q x obs

private theorem same (p : Check A) : Extends p p := fun _ _ _ h => h

private theorem bind {p q : Check A} {f g : A → Check B}
    (head : Extends p q) (tail : ∀ x, Extends (f x) (g x)) :
    Extends (next p f) (next q g) := by
  intro w x obs run
  obtain ⟨v,ls,rs,first,last,rfl⟩ := parts run
  exact WhirHonestLoop.join (head first) (tail v last)

variable (pr : Digest) (fuel : ℕ) {lo hi : ℕ} (le : lo ≤ hi)
include le

theorem reciprocal {len : ℕ} (t : Table len) (pre : Input) :
    Extends (retry pr fuel t lo pre) (retry pr fuel t hi pre) := by
  induction lo generalizing hi pre with
  | zero =>
    intro w x obs h
    have no : (none : Option (Input × WhirGoldFour.K)) = some x := congrArg Prod.fst h
    contradiction
  | succ n ih =>
    cases hi with
    | zero => omega
    | succ m =>
      rw [retry,retry]
      apply bind (same _)
      intro z
      split
      · exact same _
      · exact ih (Nat.le_of_succ_le_succ le) _

theorem groups {len : ℕ} (n : ℕ) (rs : Fin n → Rows len) (pre : Input) :
    Extends (challenges pr fuel lo n rs pre) (challenges pr fuel hi n rs pre) := by
  induction n generalizing pre with
  | zero => exact same _
  | succ n ih =>
    rw [challenges,challenges]
    apply bind (same _)
    intro y
    apply bind (reciprocal pr fuel le _ _)
    intro z
    apply bind (ih _ _)
    exact fun _ => same _

variable {s t : Setup} {n m r : ℕ}

theorem branch (p : WhirDeltaParent.Parent) (c : Chain s n m) (a : Memory) (x : Plan s r)
    (f : Flags s) (data : WhirGkrTerminal.Data s) (msg : WhirTerminalWire.Message data) :
    Extends (produce pr fuel lo p c a x f data msg) (produce pr fuel hi p c a x f data msg) := by
  unfold produce WhirHonestDeltaSampler.generate WhirHonestLookupSampler.prepare
  apply bind
  · apply bind
    · apply bind (same _)
      intro child
      apply bind (groups pr fuel le _ _ _)
      exact fun _ => same _
    · exact fun _ => same _
  · exact fun _ => same _

variable {k i pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (a : Memory) (u : Recipe l z s t n m k) (h : Fields i k) (v : Fin 4 → Digest)
    (b : Chain s n m) (d : Chain t n m)

theorem pair :
    Extends (generate pr fuel lo a u h v b d) (generate pr fuel hi a u h v b d) := by
  unfold generate WhirHonestProducerPair.br WhirHonestProducerPair.ks
  apply bind (branch pr fuel le _ _ _ _ _ _ _)
  intro first
  apply bind (branch pr fuel le _ _ _ _ _ _ _)
  exact fun _ => same _

theorem guarded :
    Extends (checked pr fuel lo a u h v b d) (checked pr fuel hi a u h v b d) := by
  intro w out obs run
  obtain ⟨ok,good⟩ := (exact_run pr fuel lo a u h v b d out).mp run
  exact (exact_run pr fuel hi a u h v b d out).mpr
    ⟨pair pr fuel le a u h v b d ok,good⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestRetryExtension
