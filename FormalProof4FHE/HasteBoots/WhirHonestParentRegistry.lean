module
public import FormalProof4FHE.HasteBoots.WhirHonestParentChoice

@[expose] public section
/-! Compile the public PBS request decoded from the submitted parent. A malformed parent has no entry. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestParentRegistry
open WhirPbsCase (Request build)
open WhirHonestStreamProfile (Profile profile)
open WhirForkPath (Public)
open WhirAuxFork (Parent)
open WhirHonestParentReplay (agrees)
open WhirPbsRelation (Registered)
open WhirStageReader (stages)
open WhirRootRegistration (packets)
open WhirMultiplicity (publicData)
open WhirGkrCircuit (registered)
open WhirTerminalMachine (design)
open WhirLiftTerminal (jobs)
noncomputable section

structure Entry (r : Profile) where
  request : Request
  shape : profile (build request) = r

def compiled (x : Request) :
    Public (build x).n (build x).m (build x).k :=
  let c := build x
  let _ := c.nz
  publicData c.ctx (registered (design (jobs (stages c.l c.z (packets c.reg)))))

variable {r : Profile}

def data (e : Entry r) : Public r.n r.m r.k :=
  e.shape ▸ (show Public (profile (build e.request)).n (profile (build e.request)).m
    (profile (build e.request)).k from compiled e.request)

theorem binding (e : Entry r) (a : Parent) :
    (data e).ctx = r.ctx ∧ Registered ((data e).circuit a) e.request.claim := by
  obtain ⟨x,h⟩ := e
  subst r
  exact ⟨rfl,WhirPbsCase.registered x a⟩

variable (read : Parent → Option (Entry r)) (fallback : Entry r)

def rule : Public r.n r.m r.k :=
  ⟨r.ctx,fun a => (data ((read a).getD fallback)).circuit a,
    fun a => (data ((read a).getD fallback)).br a,
    fun a => (data ((read a).getD fallback)).ks a⟩

theorem matchAt (a : Parent) (e : Entry r) (h : read a = some e) :
    agrees (rule read fallback) (data e) a := by
  dsimp only [agrees,rule]
  rw [h]
  exact ⟨(binding e a).1.symm,rfl,rfl,rfl⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestParentRegistry
