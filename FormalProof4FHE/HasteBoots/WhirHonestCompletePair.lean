module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteCost
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteSupply
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteBundle

@[expose] public section
/-! Run both registered opening checks on the same parent and charge their combined cost. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompletePair
open InputIndexedOracle NativeTranscript
open WhirHonestCompleteSupply (Issued accepted)
open WhirHonestCompleteClear (Safe)
open WhirHonestCompleteCost (price total)
open WhirHonestMining (Good)
open WhirMainStages (bits)
open WhirTableInput (payload)
open WhirRootRegistration (packets)
open WhirHonestLoop (Run)
open WhirHonestAdaptiveReceipts (checks)
open WhirAuxFork (Parent)
open WhirLogSelection (Case)
open WhirGroundQueries (answer)
open WhirPreludeTrace (events)
noncomputable section

variable (c : Case) (hl : 0 < c.gl) (hr : 0 < c.gr) (a : Parent)
    (w : World) (l r : List Observation)

structure Supplied : Prop where
  left : Issued c.d (bits c.pow18) c.x c.lc c.fuel _ (packets c.reg a).left.payload _
    w l (payload c.left c.rl hl a)
  right : Issued c.d (bits c.pow18) c.y c.rc c.fuel _ (packets c.reg a).right.payload _
    w r (payload c.right c.rr hr a)

theorem run (ok : Supplied c hl hr a w l r) (pos : 0 < c.fuel)
    (x : Safe c.d c.fuel w l) (y : Safe c.d c.fuel w r)
    (good : Good (if c.pow18 then 18 else 17) 267 w) :
    ∃ ys, Run w (checks c hl hr a) () ys ∧
      ys.length ≤ price c.fuel c.gl + price c.fuel c.gr := by
  have found : answer (checks c hl hr a) w = some () :=
    (WhirHonestPrepare.success w _ _ _).mpr
      ⟨(),accepted _ _ _ _ _ _ _ _ _ _ _ pos x good ok.left,
        accepted _ _ _ _ _ _ _ _ _ _ _ pos y good ok.right⟩
  refine ⟨events w _,WhirHonestCombined.observed w found,?_⟩
  exact WhirHonestStageRisk.seqCost (WhirSharedMachine.shared w)
    (total w c.lc c.d c.fuel _ (bits c.pow18) c.x _ (packets c.reg a).left.payload
      (payload c.left c.rl hl a))
    (fun _ => total w c.rc c.d c.fuel _ (bits c.pow18) c.y _ (packets c.reg a).right.payload
      (payload c.right c.rr hr a))

end
end FormalProof4FHE.HasteBoots.WhirHonestCompletePair
