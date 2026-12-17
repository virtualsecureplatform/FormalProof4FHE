module
public import FormalProof4FHE.HasteBoots.WhirHonestCompletePath
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteLogs

@[expose] public section
/-! Compose the generated branch log with both registered stages and main openings. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompletePrelude
open InputIndexedOracle NativeTranscript
open WhirHonestLoop (Run)
open WhirHonestCompletePath (longer)
open WhirLookupRegistration (rawBefore before)
open WhirHonestParentChecked (receipts staged)
open WhirHonestAdaptiveReceipts (checks)
open WhirHonestAdaptiveWire (wire)
open WhirHonestCompleteLogs (Pair both included)
open WhirPreludeAudit (Returns guarded)
open WhirRootRegistration (packets)
open WhirAuxFork (Parent)
open WhirMultiplicity (Body)
open WhirLogSelection (Case)
open WhirLiftTerminal (jobs)
open WhirWirePrelude (extend)
open WhirHonestAdaptivePlan (cost value)
noncomputable section

variable (c : Case) (hl : 0 < c.gl) (hr : 0 < c.gr) (w : World)
  (a : Parent) (b : Body c.k)

abbrev job := jobs (wire c hl hr).stages
abbrev program := before c.d c.fuel c.attempts c.br c.ks (wire (staged c) hl hr).mode
abbrev original := rawBefore c.d c.fuel c.attempts c.br c.ks c.mode

theorem anchors {l : List Observation} (ok : WhirMuGate.Pair c.l c.z c.d c.fuel (packets c.reg) a w l)
    (xs ys : List Observation) :
    WhirMuGate.Pair c.l c.z c.d c.fuel (packets c.reg) a w ((l ++ xs) ++ ys) := by
  have sub := (List.sublist_append_left l xs).trans (List.sublist_append_left _ ys)
  constructor
  · obtain ⟨x,y,h,r⟩ := ok.1
    exact ⟨x,y,h,WhirPreludeTrace.extend r sub⟩
  · obtain ⟨x,y,h,r⟩ := ok.2
    exact ⟨x,y,h,WhirPreludeTrace.extend r sub⟩

structure Branches (xs : List Observation) : Prop where
  plain : c.mode.gate = none
  raw : Run w (original c) (a,b) xs
  linked : Returns w (guarded c.d c.fuel c.attempts c.mode (job c hl hr)) (a,b)
  starts : WhirMuGate.Pair c.l c.z c.d c.fuel (packets c.reg) a w xs

set_option maxHeartbeats 800000 in
theorem execute {xs x y ys : List Observation}
    (ok : Branches c hl hr w a b xs) (stages : Pair w c a x y)
    (main : Run w (checks c hl hr a) () ys) :
    value (program c hl hr) w = some (a,b) ∧
    cost (program c hl hr) w ≤ xs.length + (c.rl+c.rr+8)*(c.fuel+3) + ys.length := by
  obtain ⟨run,le⟩ := both w c a x y stages
  let m := extend c.mode (receipts c)
  let n := extend m (checks c hl hr)
  have first := WhirHonestCompletePath.append c.d c.fuel c.attempts c.mode w (receipts c) ok.raw run
  have second := WhirHonestCompletePath.append c.d c.fuel c.attempts m w (checks c hl hr) first main
  have beforeChecks := longer c.d c.fuel c.attempts c.mode w (job c hl hr) (receipts c)
    ok.linked (congrArg Prod.fst run)
  have afterChecks := longer c.d c.fuel c.attempts m w (job c hl hr) (checks c hl hr)
    beforeChecks (congrArg Prod.fst main)
  have done : Run w (program c hl hr) (a,b) ((xs ++ (x ++ y)) ++ ys) :=
    WhirHonestCompleteAudit.release c.l c.z c.d c.fuel c.attempts n (packets c.reg)
      (job c hl hr) ok.plain second afterChecks (included _ _ _ _ _ stages xs ys)
      (anchors c w a ok.starts _ _)
  refine ⟨congrArg Prod.fst done,?_⟩
  unfold cost
  rw [done]
  change ((xs ++ (x ++ y)) ++ ys).length ≤ _
  rw [List.length_append,List.length_append]
  exact Nat.add_le_add (Nat.add_le_add le_rfl le) le_rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestCompletePrelude
