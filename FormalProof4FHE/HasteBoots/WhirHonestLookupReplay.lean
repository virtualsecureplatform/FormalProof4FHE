module
public import FormalProof4FHE.HasteBoots.WhirHonestDeltaSampler

@[expose] public section
/-! An accepted table draw supplies the weights needed by the lookup
verifier. The generator and verifier therefore agree on every query. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestLookupReplay
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirLookupRegistration (Setup verify)
open WhirGkrLayout (Chain)
open WhirOtp (Memory)
open WhirHonestPointers (Plan)
open WhirHonestChainWriter (Flags)
open WhirHonestDeltaSampler (generate session branch completed)
open WhirHonestLookupSampler (passed)
open WhirHonestLoop (Run pure_run)
open WhirDeltaParent (Parent deltaTag)
open WhirDeltaExecution (Built)
open WhirLookupTop (frame)
open WhirLookupWeights (build)
open WhirForkExecution (scalar)
open WhirTopFraction (registration)
noncomputable section

variable {s : Setup} {n m r : ℕ} (pr : Digest) (fuel attempts : ℕ)
    (p : Parent) (c : Chain s n m) (a : Memory) (x : Plan s r) (f : Flags s)
    (suffix : Chain s n m → Input)
    {w : World} {obs : List Observation} {d : Chain s n m} {z : K}

def reg (b : Chain s n m) := registration s b.stage.top b.stage.draws b.stage.delta

theorem weights (h : Run w (generate pr fuel attempts p c a x f suffix) (d,z) obs) :
    ∃ v, build (reg (completed a x f d z)) = some v := by
  obtain ⟨_,_,_,_,_,_,_,_,hd,_⟩ :=
    WhirHonestDeltaSampler.recorded pr fuel attempts p c a x f suffix h
  let b := completed a x f d z
  have ready := WhirLookupRegistration.valid s pr fuel attempts
    (fun i => WhirMultiProof.extValue (b.stage.top.sums i)) b.stage.delta (passed hd)
  exact ready

theorem replay (h : Run w (generate pr fuel attempts p c a x f suffix) (d,z) obs)
    {v : ℕ → K} (hb : build (reg (completed a x f d z)) = some v) :
    Run w (verify s pr fuel attempts (branch pr fuel p a x f suffix d))
      (reg (completed a x f d z),v) obs := by
  obtain ⟨first,mid,post,l0,l1,l2,l3,hc,hd,hg,sub,hz,rfl⟩ :=
    WhirHonestDeltaSampler.recorded pr fuel attempts p c a x f suffix h
  let b := completed a x f d z
  let pre := first ++ frame b.stage.top
  have path := WhirHonestDeltaSampler.layers pr fuel a x f suffix (d := d) b.stage.draws hg
  have full : pre ++ mid.drop pre.length = mid :=
    (congrArg (· ++ mid.drop pre.length) (List.prefix_iff_eq_take.mp sub)).trans
      (List.take_append_drop _ _)
  have delta : Run w (scalar pr fuel deltaTag
      (first ++ (frame b.stage.top ++ (mid.drop pre.length ++ suffix d)))) (post,z) l3 := by
    rw [← List.append_assoc,← List.append_assoc,full]
    exact hz
  have pureBuild : Run w (.pure (build (reg b))) v [] := by
    rw [show build (reg b) = some v from hb]
    exact pure_run _ _
  rw [verify,List.append_assoc,List.append_assoc,← List.append_nil ([] : List Observation)]
  exact WhirHonestLoop.join hc (WhirHonestLoop.join hd (WhirHonestLoop.join path
    (WhirHonestLoop.join delta (WhirHonestLoop.join pureBuild (pure_run _ _)))))

theorem verified (h : Run w (generate pr fuel attempts p c a x f suffix) (d,z) obs) :
    ∃ out, Run w (verify s pr fuel attempts (branch pr fuel p a x f suffix d)) out obs := by
  obtain ⟨v,hv⟩ := weights pr fuel attempts p c a x f suffix h
  exact ⟨_,replay pr fuel attempts p c a x f suffix h hv⟩

theorem aligned (h : Run w (generate pr fuel attempts p c a x f suffix) (d,z) obs)
    {data : WhirGkrTerminal.Data s} {msg : WhirTerminalWire.Message data}
    (eq : session a x f suffix d = WhirTerminalWire.session data msg)
    (log : List Observation) (out : Built) :
    WhirTerminalWire.Aligned data msg pr fuel attempts w log (branch pr fuel p a x f suffix d)
      out (completed a x f d z) := by
  have run := WhirHonestDeltaSampler.inspect pr fuel attempts p c a x f suffix h
  rw [eq] at run
  exact ⟨congrArg (WhirGkrLink.segment pr fuel) eq,fun _ t =>
    WhirPreludeAudit.unique (WhirPreludeAudit.collected pr fuel attempts t) (passed run).1⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestLookupReplay
