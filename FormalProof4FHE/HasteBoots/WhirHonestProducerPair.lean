module
public import FormalProof4FHE.HasteBoots.WhirHonestCommitPlan

@[expose] public section
/-! Run both branch producers. When the recipe holds the resulting
chains, replay of the serialized prelude has exactly the producer log. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestProducerPair
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup rawBefore)
open WhirHonestCommitPlan (Fields context path write)
open WhirHonestPreludePair (par)
open WhirHonestPackagePrelude (Branches)
open WhirHonestPackageSampler (Recipe left right)
open WhirHonestBranchProducer (produce replay)
open WhirHonestLoop (Run parts done pure_run)
open WhirForkExecution (Check next)
open WhirGkrLayout (Chain)
open WhirDeltaExecution (Built)
open WhirOtp (Memory)
open WhirStageReader (Spec)
noncomputable section

variable {s t : Setup} {n m k i pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (pr : Digest) (fuel attempts : ℕ) (a : Memory) (u : Recipe l z s t n m k)
    (h : Fields i k) (v : Fin 4 → Digest) (b : Chain s n m) (d : Chain t n m)

def br := produce pr fuel attempts (context h v h.br (v 1)) b a (left u) u.flags.left
  u.base.job.layout.left.data u.base.job.left

def ks := produce pr fuel attempts (context h v h.ks (v 2)) d a (right u) u.flags.right
  u.base.job.layout.right.data u.base.job.right

def generate : Check ((Chain s n m × Built) × (Chain t n m × Built)) :=
  next (br pr fuel attempts a u h v b) fun x =>
  next (ks pr fuel attempts a u h v d) fun y =>
  .pure (some (x,y))

def output (x y : Built) := ((u.base.job.layout.plan.left,x),(u.base.job.layout.plan.right,y))

variable {w : World} {x y : Built} {obs : List Observation}

theorem split :
    Run w (generate pr fuel attempts a u h v b d) (output u x y) obs ↔
      ∃ ls rs, Run w (br pr fuel attempts a u h v b) (u.base.job.layout.plan.left,x) ls ∧
        Run w (ks pr fuel attempts a u h v d) (u.base.job.layout.plan.right,y) rs ∧ obs = ls ++ rs := by
  constructor
  · intro run
    obtain ⟨p,ls,_,l,r,rfl⟩ := parts run
    obtain ⟨q,rs,_,r,ret,rfl⟩ := parts r
    obtain ⟨eq,rfl⟩ := done ret
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨ls,rs,l,r,by rw [List.append_nil]⟩
  · rintro ⟨ls,rs,l,r,rfl⟩
    unfold generate
    rw [← List.append_nil rs]
    apply WhirHonestLoop.join l
    apply WhirHonestLoop.join r
    exact pure_run _ _

theorem branches (run : Run w (generate pr fuel attempts a u h v b d) (output u x y) obs) :
    Branches pr fuel attempts (write pr fuel a u h v) w (path pr fuel a u h v w x y) a u := by
  obtain ⟨ls,rs,l,r,_⟩ := (split pr fuel attempts a u h v b d).mp run
  exact ⟨⟨b,ls,l,rfl⟩,⟨d,rs,r,rfl⟩⟩

theorem exact_log (run : Run w (generate pr fuel attempts a u h v b d) (output u x y) obs) :
    Run w (rawBefore pr fuel attempts s t (write pr fuel a u h v))
      (par (write pr fuel a u h v) w (path pr fuel a u h v w x y),h.body) obs := by
  obtain ⟨ls,rs,l,r,rfl⟩ := (split pr fuel attempts a u h v b d).mp run
  unfold br at l
  unfold ks at r
  have lrun := replay _ _ _ _ _ _ _ _ _ _ l
  have rrun := replay _ _ _ _ _ _ _ _ _ _ r
  unfold rawBefore
  rw [← List.append_nil rs,← List.nil_append (rs ++ []),← List.nil_append (ls ++ _)]
  apply WhirHonestLoop.join (pure_run _ _)
  apply WhirHonestLoop.join lrun
  apply WhirHonestLoop.join (pure_run _ _)
  apply WhirHonestLoop.join rrun
  exact rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestProducerPair
