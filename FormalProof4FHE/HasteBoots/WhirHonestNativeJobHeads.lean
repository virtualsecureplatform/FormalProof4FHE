module
public import FormalProof4FHE.HasteBoots.WhirHonestNativePacketHeads
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteIssue

@[expose] public section
/-! Retargeting and installing readers preserve the two seed prefixes.
The branch parents are independent of the two delta output witnesses. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeJobHeads
open InputIndexedOracle NativeTranscript
open WhirHonestCompleteAnchor (Includes)
open WhirHonestCompleteInstalled (target selected)
open WhirHonestCompleteWritten (Headers)
open WhirHonestCompiledWriter (Valid trace)
open WhirHonestQuerySchedule (Job fixed plan)
open WhirHonestPackageSampler (left right)
open WhirHonestChainWriter (write)
open WhirHonestNativePacketHeads (Anchored installed)
open WhirLookupRegistration (Branch branch)
open WhirDeltaExecution (Built)
open WhirFixedAssignment (Fixed)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : WhirOodBinding.Auxiliary S R q g)
    (layout : WhirHonestLayout.Layout) (u : Fixed) (w : World) (j : Job u)
local notation "v" => target aux layout u w j
local notation "x" => selected u w j

def SeedHeads (b : Branch u.base.br) (d : Branch u.base.ks) :=
  Includes u.base.d u.base.fuel u.base.attempts w b
    (write j.b u.aux (left j.seed) j.seed.flags.left) j.seed.br.head ∧
  Includes u.base.d u.base.fuel u.base.attempts w d
    (write j.d u.aux (right j.seed) j.seed.flags.right) j.seed.ks.head

theorem retarget (b : Branch u.base.br) (d : Branch u.base.ks) (h : SeedHeads u w j b d) :
    Anchored u.base.d u.base.fuel u.base.attempts u.aux x w b d := by
  have reader := WhirHonestReaderFixed.plans
    (WhirHonestReaderTape.recorded (fixed u j) (plan u j) w) (fixed u j) (plan u j)
  have job := WhirHonestRetarget.plans j.seed j.b j.d j.pos
  have hl : left x = left j.seed := reader.1.trans job.1
  have hr : right x = right j.seed := reader.2.trans job.2
  unfold Anchored
  rw [hl,hr]
  exact h

theorem all (built : ∃ i k, Valid v x w aux layout j.h i k)
    (h : ∀ i k, let p := trace v x w aux layout j.h i k
                SeedHeads u w j (branch u.base.br p.start p.left) (branch u.base.ks p.start p.right)) :
    ∀ i k, Headers v x w aux layout j.h i k := by
  obtain ⟨i,k,ok⟩ := built
  have yes := installed w v x aux layout j.h i k ok (retarget u w j _ _ (h i k))
  intro m n
  exact yes

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeJobHeads
