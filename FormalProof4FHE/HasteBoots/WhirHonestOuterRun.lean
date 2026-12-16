module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveOutput
public import FormalProof4FHE.HasteBoots.WhirHonestRuleRisk

@[expose] public section
/-! Lift accepted outer checks to a single command budget that includes
collection. The analysis index does not change the verification program. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestOuterRun
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirLogSelection (Case)
open WhirHonestAdaptiveWire (wire)
open WhirHonestAdaptiveVerifier (Selection program)
open WhirHonestAdaptivePlan (value cost charge result)
open WhirSharedMachine (history shared)
open WhirRepresentative (step)
open WhirLookupRegistration (Setup)
open WhirTableInput (groups payload)
open WhirForkVerifier (Result)
open WhirGroundQueries (answer)
noncomputable section

variable {br ks : Setup} {index n m k : ℕ} [NeZero k]
    (pow18 : Bool) (pr ctx : Digest) (q : ℕ)

def core (s : Selection br ks index n m k) :=
  WhirCausalVerifier.program pow18 pr q s.fuel s.attempts s.mode s.stages ctx

theorem reindex (q' : ℕ) (s : Selection br ks index n m k) :
    core pow18 pr ctx q s = core pow18 pr ctx q' s := by
  rfl

theorem lift {X : Type} (pre : OracleProgram.Program X) (choose : X → Selection br ks index n m k)
    (w : World) (v : Result k) (limit : ℕ)
    (room : cost pre w + q ≤ limit)
    (hit : (history (step k) q (core pow18 pr ctx q (choose (answer pre w))) w).1 =
      .inr (some v)) :
    (history (step k) limit (program pow18 pr ctx limit pre choose) w).1 = .inr (some v) := by
  rw [WhirPrefixCongruence.done] at hit ⊢
  let f := fun x => core pow18 pr ctx limit (choose x)
  change cost (OracleProgram.bind pre f) w ≤ limit ∧ value (OracleProgram.bind pre f) w = some v
  rw [charge,result]
  rw [reindex pow18 pr ctx q limit] at hit
  exact ⟨(Nat.add_le_add_left hit.1 _).trans room,hit.2⟩

variable (c : Case) (hl : 0 < c.gl) (hr : 0 < c.gr)

def raw :=
  let _ := c.nz
  WhirInputAudit.verifier c.l c.z c.pow18 c.d c.budget c.fuel c.attempts c.mode c.reg c.ctx
    c.left c.right c.x c.y c.lc c.rc

theorem accepted (w : World) (v : Result c.k) (ok : value (raw c) w = some v) :
    let _ := c.nz
    (history (step c.k) c.budget (core c.pow18 c.d c.ctx c.budget (wire c hl hr)) w).1 =
      .inr (some v) := by
  let _ := c.nz
  obtain ⟨a,p,o⟩ := v
  obtain ⟨_,_,hit,_⟩ := WhirPointwiseAudit.deterministic c.l c.z c.pow18 c.d c.budget c.fuel
    c.attempts c.mode c.reg c.ctx c.left c.right c.x c.y c.lc c.rc w a p o ok
  exact hit

end
end FormalProof4FHE.HasteBoots.WhirHonestOuterRun
