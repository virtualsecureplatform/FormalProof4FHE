module
public import FormalProof4FHE.HasteBoots.WhirHonestWireSafety
public import FormalProof4FHE.HasteBoots.WhirHonestOuterRun

@[expose] public section
/-! The binding check uses the primary log. Transfer its two word and
mask equalities to a completed joint history on the very same tape. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWireBinding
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

theorem complete {A : Type} (p : OracleProgram.Program A) (q : ℕ) (w : World)
    (v : A) (hit : (history OracleProgramMachine.step q p w).1 = .inr v) :
    (history OracleProgramMachine.step q p w).2 = path p w := by
  have le := ((WhirPrefixCongruence.done q v).mp hit).1
  rw [history,OracleProgramMachine.take_run,(WhirPrefixCongruence.prefix_data _ _ _).1]
  exact List.take_of_length_le le

variable (c : Case) (hl : 0 < c.gl) (hr : 0 < c.gr)
    (joint : WhirForkExecution.Check (Result c.k)) (w : World)
    (a : Parent) (p : Wire c.k) (o : Output c.k)

def primary :=
  let _ := c.nz
  core c.pow18 c.d c.ctx c.budget (wire c hl hr)

theorem localCheck (ok : value (raw c) w = some (a,p,o)) :
    (history (step c.k) c.budget (primary c hl hr) w).1 = .inr (some (a,p,o)) ∧
    Bound c hl hr (primary c hl hr) w a := by
  let _ := c.nz
  obtain ⟨_,_,hit,bound,_⟩ := WhirPointwiseAudit.deterministic c.l c.z c.pow18 c.d c.budget c.fuel
    c.attempts c.mode c.reg c.ctx c.left c.right c.x c.y c.lc c.rc w a p o ok
  exact ⟨hit,bound⟩

theorem transfer {xs : List Observation}
    (ok : value (raw c) w = some (a,p,o))
    (hit : (history (step c.k) c.budget joint w).1 = .inr (some (a,p,o)))
    (logs : path joint w = xs ++ path (primary c hl hr) w)
    (clean : Clean w xs) (safe : Safe (step c.k) joint c.budget w) :
    Bound c hl hr joint w a := by
  obtain ⟨done,check⟩ := localCheck c hl hr w a p o ok
  have h := forest (step c.k) (primary c hl hr) joint c.budget c.budget w xs
    (by rw [complete _ _ _ _ hit,complete _ _ _ _ done,logs]) clean safe.1 safe.2
  simp only [Bound,WhirWireAudit.binding,WhirMainWire.Bound,rows h,masks h] at check
  exact check

end
end FormalProof4FHE.HasteBoots.WhirHonestWireBinding
