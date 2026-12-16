module
public import FormalProof4FHE.HasteBoots.WhirHonestWireBinding
public import FormalProof4FHE.HasteBoots.WhirHonestOuterRun

@[expose] public section
/-! A completed primary run can be rechecked with a larger history bound. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWireExtend
open WhirHonestWireBinding (primary complete localCheck)
open WhirTableInput (groups payload passes)
open WhirRootRegistration (root)
open InputIndexedOracle NativeTranscript
open WhirLogSelection (Case)
open WhirHonestOuterRun (core raw)
open WhirHonestAdaptiveWire (wire)
open WhirHonestAdaptivePlan (value)
open WhirHonestFoldWire (Bound)
open WhirHonestWireKeys (Clean forest)
open WhirHonestWireSafety (Safe)
open WhirHonestWireForest (rows masks)
open WhirSharedMachine (history)
open WhirRepresentative (step)
open WhirMerkleCache (cache)
open WhirLifetimeSearch (path)
open WhirAuxFork (Parent)
open WhirForkVerifier (Result Wire Output)
noncomputable section

variable (c : Case) (hl : 0 < c.gl) (hr : 0 < c.gr)
    (w : World) (a : Parent) (p : Wire c.k) (o : Output c.k)

theorem accept (left : passes c.left c.rl (root a) = true)
    (right : passes c.right c.rr (root a) = true)
    (hit : (history (step c.k) c.budget (primary c hl hr) w).1 = .inr (some (a,p,o)))
    (bound : Bound c hl hr (primary c hl hr) w a) :
    value (raw c) w = some (a,p,o) := by
  let _ := c.nz
  apply (WhirInputAudit.accepted c.l c.z c.pow18 c.d c.budget c.fuel c.attempts c.mode c.reg c.ctx
    c.left c.right c.x c.y c.lc c.rc w _).mpr
  refine ⟨hl,hr,?_,left,right⟩
  let lg := groups c.left c.rl hl
  let rg := groups c.right c.rr hr
  let wl := payload c.left c.rl hl
  let wr := payload c.right c.rr hr
  unfold WhirInputAudit.base
  rw [WhirFinishedAudit.run_eq c.l c.z c.pow18 c.d c.budget c.fuel c.attempts c.mode c.reg c.ctx
    lg rg c.x c.y c.lc c.rc wl wr w]
  exact (WhirWireAudit.release_iff c.l c.z c.pow18 c.d c.budget c.fuel c.attempts c.mode c.reg c.ctx
    lg rg c.x c.y c.lc c.rc wl wr w a p o).mpr ⟨hit,bound⟩

theorem extend {k : ℕ} (r s : WhirForkExecution.Check (Result k)) (v : Result k)
    {q t : ℕ} (le : q ≤ t) (same : s = r)
    (hit : (history (step k) q r w).1 = .inr (some v)) :
    (history (step k) t s w).1 = .inr (some v) ∧ cache (step k) s t w = cache (step k) r q w := by
  subst s
  have done := (WhirPrefixCongruence.done q _).mp hit
  have yes := (WhirPrefixCongruence.done t _).mpr ⟨done.1.trans le,done.2⟩
  refine ⟨yes,?_⟩
  unfold cache WhirSharedMachine.seen
  rw [complete _ _ _ _ yes,complete _ _ _ _ hit]

end
end FormalProof4FHE.HasteBoots.WhirHonestWireExtend
