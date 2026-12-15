module
public import FormalProof4FHE.HasteBoots.WhirHonestPackageWriter

@[expose] public section
/-! Sample both payloads and populate the arithmetic package. The
template fixes the layout, chain challenges and terminal registry. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestPackageSampler
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirOtp (Memory)
open WhirLookupRegistration (Setup)
open WhirStageReader (Spec Package Message resize)
open WhirHonestRegisteredPlan (Member plan)
open WhirHonestPackageWriter (Choices build)
open WhirHonestStagePair (both)
open WhirHonestLoop (Run parts done pure_run)
open WhirForkExecution (Check next)
open WhirHonestStageFailure (Failure)
noncomputable section

variable {s t : Setup} {n m k pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}

structure Recipe (l : Spec pl rl) (z : Spec pk rr) (s t : Setup) (n m k : ℕ) where
  base : Package l z s t n m k
  br : WhirHonestStageSampler.Plan (resize l base.leftWidth)
  ks : WhirHonestStageSampler.Plan (resize z base.rightWidth)
  leftTail : Memory
  rightTail : Memory
  leftMember : Member base.left br.src.v
  rightMember : Member base.right ks.src.v
  flags : Choices s t

variable (pr : Digest) (fuel : ℕ) (a : Memory) (u : Recipe l z s t n m k)

def left := plan u.base.left u.br.src.v u.leftTail u.leftMember
def right := plan u.base.right u.ks.src.v u.rightTail u.rightMember

abbrev Pair := Message (resize l u.base.leftWidth) × Message (resize z u.base.rightWidth)

def fill (out : Pair u) : Package l z s t n m k :=
  {u.base with left := {u.base.left with payload := out.1}
               right := {u.base.right with payload := out.2}}

def assemble (out : Pair u) := build a (fill u out) (left u) (right u) u.flags

def generate : Check (Package l z s t n m k) :=
  next (both pr fuel a u.br u.ks) fun out => .pure (some (assemble a u out))

variable {w : World} {obs : List Observation} {pkg : Package l z s t n m k}

theorem exact_run :
    Run w (generate pr fuel a u) pkg obs ↔
      ∃ out, Run w (both pr fuel a u.br u.ks) out obs ∧ pkg = assemble a u out := by
  unfold generate
  constructor
  · intro h
    obtain ⟨out,xs,ys,ok,ret,rfl⟩ := parts h
    obtain ⟨eq,rfl⟩ := done ret
    rw [List.append_nil]
    exact ⟨out,ok,eq.symm⟩
  · rintro ⟨out,ok,rfl⟩
    rw [← List.append_nil obs]
    exact WhirHonestLoop.join ok (pure_run _ _)

theorem success :
    (∃ p log, Run w (generate pr fuel a u) p log) ↔
      ¬ Failure pr fuel w _ a u.br ∧ ¬ Failure pr fuel w _ a u.ks := by
  rw [← WhirHonestStagePair.succeeds]
  constructor
  · rintro ⟨_,log,h⟩
    obtain ⟨out,ok,_⟩ := (exact_run pr fuel a u).mp h
    exact ⟨out,log,ok⟩
  · rintro ⟨out,log,h⟩
    exact ⟨_,log,(exact_run pr fuel a u).mpr ⟨out,h,rfl⟩⟩

theorem truthful (h : Run w (generate pr fuel a u) pkg obs) :
    ObservationReplay.Agrees (WhirSharedMachine.shared w) obs := by
  obtain ⟨_,ok,_⟩ := (exact_run pr fuel a u).mp h
  exact WhirHonestStagePair.truthful pr fuel a u.br u.ks ok

theorem claims (h : Run w (generate pr fuel a u) pkg obs) :
    pkg.job.layout.plan.claims = WhirHonestArithmetic.words a pkg.job.layout.plan u.flags.claims := by
  obtain ⟨out,_,rfl⟩ := (exact_run pr fuel a u).mp h
  exact WhirHonestPackageWriter.claims a (fill u out) (left u) (right u) u.flags

end
end FormalProof4FHE.HasteBoots.WhirHonestPackageSampler
