module
public import FormalProof4FHE.HasteBoots.WhirHonestRechain
public import FormalProof4FHE.HasteBoots.WhirHonestChainPosition

@[expose] public section
/-! Install the two generated chains without changing stage inputs,
terminal messages, table pointers, or circuit placement. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestRefresh
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirStageReader (Spec Package)
open WhirHonestPackageSampler (Recipe left right)
open WhirHonestRechain (Prefix branch retained unchanged)
open WhirHonestChainPosition (Same)
open WhirTerminalCircuit (Region beginAt)
noncomputable section

variable {s t : Setup} {n m k pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}

def region {c fresh : Chain s n m} (r : Region c) (h : Same c fresh) : Region fresh where
  data := r.data
  endAt := by
    unfold beginAt
    rw [h.loc,h.mult]
    exact r.endAt

variable (u : Recipe l z s t n m k) (b : Chain s n m) (d : Chain t n m)

structure Fits : Prop where
  leftPos : Same u.base.job.layout.plan.left b
  rightPos : Same u.base.job.layout.plan.right d
  leftQuery : Prefix u.base.left b
  rightQuery : Prefix u.base.right d

variable (ok : Fits u b d)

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

def base : Package l z s t n m k where
  job := job u b d ok
  space := space u b d ok
  leftWidth := u.base.leftWidth
  rightWidth := u.base.rightWidth
  left := branch u.base.left b ok.leftQuery
  right := branch u.base.right d ok.rightQuery

def recipe : Recipe l z s t n m k where
  base := base u b d ok
  br := u.br
  ks := u.ks
  leftTail := u.leftTail
  rightTail := u.rightTail
  leftMember := retained u.base.left b ok.leftQuery _ u.leftMember
  rightMember := retained u.base.right d ok.rightQuery _ u.rightMember
  flags := u.flags

theorem plans : left (recipe u b d ok) = left u ∧ right (recipe u b d ok) = right u :=
  ⟨unchanged u.base.left b ok.leftQuery _ u.leftMember u.leftTail,
    unchanged u.base.right d ok.rightQuery _ u.rightMember u.rightTail⟩

theorem installed :
    (recipe u b d ok).base.job.layout.plan.left = b ∧
    (recipe u b d ok).base.job.layout.plan.right = d := ⟨rfl,rfl⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestRefresh
