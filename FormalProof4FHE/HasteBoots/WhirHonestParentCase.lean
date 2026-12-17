module
public import FormalProof4FHE.HasteBoots.WhirHonestParentChoice

@[expose] public section
/-! Recover the actual stages and the parent returned by an accepted statement. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestParentCase
open InputIndexedOracle NativeTranscript
open WhirLogSelection (Case)
open WhirHonestStreamProfile (Profile Choice profile window passed)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestOuterRun (core)
open WhirHonestAdaptiveClaims (completed sound)
open WhirHonestAdaptiveWire (wire)
open WhirHonestParentChoice (data)
open WhirHonestParentReplay (agrees)
open WhirPbsRelation (inconsistent)
open WhirAuxFork (Parent)
open WhirForkPath (Public)
open scoped Classical
noncomputable section

structure Rule (r : Profile) where
  pub : Public r.n r.m r.k
  ctx : pub.ctx = r.ctx
  fuel : ℕ
  size : r.n ≤ 2^94

variable (r : Profile) (u : Rule r) (c : Case)

def decode : Option (Choice r) :=
  if h : profile c = r then
    if l : 0 < c.gl then
      if t : 0 < c.gr then some (h ▸ (show Choice (profile c) from wire c l t))
      else none
    else none
  else none

def follows (a : Parent) :=
  let _ := r.nz
  ∃ s, decode r c = some s ∧ s.fuel = u.fuel ∧ agrees u.pub (data u.pub s) a

def checked (w : World) :=
  ∀ a p o, value (WhirStatement.verifier c) w = some (a,p,o) → follows r u c a

set_option maxHeartbeats 850000 in
theorem cover (eq : profile c = r) (w : World) (wrong : w ∈ inconsistent c)
    (ok : checked r u c w) :
    let _ := r.nz
    ∃ s a, decode r c = some s ∧ s.fuel = u.fuel ∧ agrees u.pub (data u.pub s) a ∧
      cost (core r.pow18 r.d u.pub.ctx (window r.n) s) w ≤ c.budget ∧
      completed r.pow18 r.d u.pub.ctx (window r.n) s w a ∧ ¬ sound s a := by
  subst r
  let _ := c.nz
  obtain ⟨a,p,o,hit,x,reg,bad⟩ := wrong
  obtain ⟨s,hs,hf,matchParent⟩ := ok a p o hit
  refine ⟨s,a,hs,hf,matchParent,?_⟩
  obtain ⟨_,le,yes⟩ := passed c w (a,p,o) hit
  obtain ⟨hl,hr,_⟩ := (WhirInputAudit.accepted c.l c.z c.pow18 c.d c.budget c.fuel c.attempts
    c.mode c.reg c.ctx c.left c.right c.x c.y c.lc c.rc w (a,p,o)).mp yes
  have e : decode (profile c) c = some (wire c hl hr) := by
    simp [decode,hl,hr]
    rfl
  cases Option.some.inj (hs.symm.trans e)
  rw [u.ctx]
  have h := WhirHonestOuterRun.accepted c hl hr w (a,p,o) yes
  rw [WhirPrefixCongruence.done,WhirHonestOuterRun.reindex _ _ _ _ (window c.n)] at h
  refine ⟨h.1,⟨p,o,?_⟩,fun good => bad (good x reg)⟩
  rw [WhirPrefixCongruence.done]
  exact ⟨h.1.trans le,h.2⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestParentCase
