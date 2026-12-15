module
public import FormalProof4FHE.HasteBoots.WhirHonestRequery
public import FormalProof4FHE.HasteBoots.WhirHonestRefresh

@[expose] public section
/-! Rebuild the stage queries for both sampled chains. Reuse the
original circuit placement, terminal messages and source plans. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestRetarget
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirStageReader (Spec Package)
open WhirHonestPackageSampler (Recipe left right)
open WhirHonestRequery (spec branch stage retained unchanged)
open WhirHonestChainPosition (Same)
open NativeRootMessage (Digest)
open WhirHonestProducerPair (generate)
open WhirHonestGuardedProducer (checked keep)
open WhirHonestDenominatorPair (GoodPair)
open WhirHonestRefresh (region)
noncomputable section

variable {s t : Setup} {n m k pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}

variable (u : Recipe l z s t n m k) (b : Chain s n m) (d : Chain t n m)

structure Positions : Prop where
  leftPos : Same u.base.job.layout.plan.left b
  rightPos : Same u.base.job.layout.plan.right d

variable (ok : Positions u b d)

def plan : WhirGkrCircuit.Plan s t n m k where
  template := u.base.job.layout.plan.template
  left := b
  right := d
  claims := u.base.job.layout.plan.claims
  gates := by
    rw [ok.leftPos.loc,ok.rightPos.loc]
    exact u.base.job.layout.plan.gates
  equations := by
    rw [ok.leftPos.mult,ok.rightPos.loc]
    exact u.base.job.layout.plan.equations

def job : WhirTerminalMachine.Job s t n m k where
  layout := ⟨plan u b d ok,region u.base.job.layout.left ok.leftPos,
    region u.base.job.layout.right ok.rightPos⟩
  left := u.base.job.left
  right := u.base.job.right

def space : WhirStageAllocation.Space (job u b d ok) where
  left := u.base.space.left
  right := u.base.space.right
  leftStart := by
    change b.stage.mult.val < u.base.space.left
    rw [ok.leftPos.mult]
    exact u.base.space.leftStart
  rightStart := by
    change d.stage.mult.val < u.base.space.right
    rw [ok.rightPos.mult]
    exact u.base.space.rightStart
  leftEnd := by
    change u.base.space.left + Fintype.card (WhirLiftSource.Target u.base.job.layout.left.data) <
      d.stage.loc.eqBase
    rw [ok.rightPos.loc]
    exact u.base.space.leftEnd
  rightEnd := u.base.space.rightEnd

def base : Package (spec u.base.left b) (spec u.base.right d) s t n m k where
  job := job u b d ok
  space := space u b d ok
  leftWidth := rfl
  rightWidth := rfl
  left := branch u.base.left b
  right := branch u.base.right d

def recipe : Recipe (spec u.base.left b) (spec u.base.right d) s t n m k where
  base := base u b d ok
  br := stage u.base.left b u.br
  ks := stage u.base.right d u.ks
  leftTail := u.leftTail
  rightTail := u.rightTail
  leftMember := retained u.base.left b u.br u.leftMember
  rightMember := retained u.base.right d u.ks u.rightMember
  flags := u.flags

theorem plans : left (recipe u b d ok) = left u ∧ right (recipe u b d ok) = right u :=
  ⟨unchanged u.base.left b u.br u.leftMember u.leftTail,
    unchanged u.base.right d u.ks u.rightMember u.rightTail⟩

theorem routes :
    WhirHonestCheckedRoutes.pair (spec u.base.left b) (spec u.base.right d) =
      WhirHonestCheckedRoutes.pair l z := by
  unfold WhirHonestCheckedRoutes.pair
  exact congrArg₂ Bool.and (WhirHonestCheckedRoutes.resized l u.base.leftWidth)
    (WhirHonestCheckedRoutes.resized z u.base.rightWidth)

variable (pr : Digest) (fuel attempts : ℕ) (a : WhirOtp.Memory)
    {i : ℕ} (h : WhirHonestCommitPlan.Fields i k) (v : Fin 4 → Digest)

theorem program (bl : Chain s n m) (dr : Chain t n m) :
    checked pr fuel attempts a (recipe u b d ok) h v bl dr =
      checked pr fuel attempts a u h v bl dr := by
  have eq : generate pr fuel attempts a (recipe u b d ok) h v bl dr =
      generate pr fuel attempts a u h v bl dr := by
    unfold generate WhirHonestProducerPair.br WhirHonestProducerPair.ks
    rw [(plans u b d ok).1,(plans u b d ok).2]
    rfl
  have guard : keep a (recipe u b d ok) = keep a u := by
    funext out
    have good : GoodPair a (recipe u b d ok) out = GoodPair a u out := by
      unfold GoodPair
      rw [(plans u b d ok).1,(plans u b d ok).2]
      rfl
    unfold keep
    by_cases yes : GoodPair a u out
    · rw [ite_eq_left (Eq.mpr good yes),ite_eq_left yes]
    · rw [ite_eq_right (fun h => yes (Eq.mp good h)),ite_eq_right yes]
  unfold checked
  rw [eq,guard]

end
end FormalProof4FHE.HasteBoots.WhirHonestRetarget
