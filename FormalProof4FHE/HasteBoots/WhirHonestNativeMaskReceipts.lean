module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskHeads
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskWire

@[expose] public section
/-! Replay both stage receipts inside the same compiled case as the compact openings. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskReceipts
open InputIndexedOracle NativeTranscript
open WhirHonestNativeMaskCase (anchor parent)
open WhirHonestCompleteLogs (Pair both)
open WhirHonestCompleteInstalled (target selected)
open WhirHonestCompleteIssue (Static)
open WhirHonestCompleteCollect (base sampled chosen)
open WhirHonestCompleteReceipt (caseAt)
open WhirHonestStreamDesign (Request)
open WhirHonestParentChecked (receipts)
open WhirHonestLoop (Run)
open WhirHonestQueryInputs (fixed plans sources)
open WhirHonestQuerySchedule (Job)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestCompleteStart (Receipts)
open WhirHonestNativeMaskWire (Collected)
open WhirHonestNativeReceipts (Evidence)
open WhirHonestCompleteCollect (price)
open WhirHonestCompleteBudget (total)
open WhirHonestCompleteSize (Limits enough)
open WhirHonestStreamPrice (cap)
open WhirHonestCompleteIssue (Frames current evidence)
open WhirForkVerifier (Wire)
open WhirHonestLoop (Run)
noncomputable section

variable (w : World)

variable (u : Fixed) (j : Job u)
    {S R : Type} {q g : ℕ} (aux : WhirOodBinding.Auxiliary S R q g)
    (l : WhirHonestLayout.Layout)
local notation "V" => target aux l u w j
local notation "X" => selected u w j
local notation "C" => current w aux l u j
local notation "P" => parent u j w aux l

def Issued (extra : ℕ) (body : Wire u.base.k) := Receipts w P C body extra

def Checks (c : WhirLogSelection.Case) (p : WhirAuxFork.Parent) :=
  ∃ (hl : 0 < c.gl) (hr : 0 < c.gr) (obs : List Observation), Run w (WhirHonestAdaptiveReceipts.checks c hl hr p) () obs ∧
    obs.length ≤ 150780

theorem combine (extra : ℕ) (body : Wire u.base.k)
    (frames : WhirHonestNativeReceipts.Proof aux l u w j body)
    (built : ∃ i k, WhirHonestCompiledWriter.Valid V X w aux l j.h i k)
    (room : total u.base extra ≤ cap)
    (cost : 150780 ≤ WhirHonestCompleteCost.price u.base.fuel u.base.gl +
      WhirHonestCompleteCost.price u.base.fuel u.base.gr)
    (main : Checks w C P) :
    Issued w u j aux l extra body := by
  obtain ⟨hl,hr,ys,run,bound⟩ := main
  obtain ⟨⟨xs,br,le⟩,i,k,pair⟩ := evidence w aux l u j P body hl hr frames built
  exact ⟨hl,hr,xs,i,k,ys,br,pair,run,
    (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add
      (Nat.add_le_add le le_rfl) (bound.trans cost))) le_rfl).trans room⟩

variable (r : Request) (ok : r.table.ready = true)
local notation "I" => base r ok
local notation "F" => fixed I
local notation "J" => chosen r ok w

private theorem extract (done : Collected r w) :
    Checks w (caseAt r ok w) (anchor w r ok) := by
  obtain ⟨_,hl,hr,_,_,right⟩ := done
  exact ⟨hl,hr,right⟩

set_option maxHeartbeats 850000 in
theorem complete (body : Wire r.table.design.c.k) (pre : Static r ok) (limits : Limits r ok)
    (hit : sampled r ok w) (frames : Evidence r ok w body)
    (cost : 150780 ≤ WhirHonestCompleteCost.price (I).c.fuel (I).c.gl +
      WhirHonestCompleteCost.price (I).c.fuel (I).c.gr) (done : Collected r w) :
    Issued w F J r.advice.aux r.layout (price r ok) body := by
  have built := WhirHonestCompleteInstalled.valid r.advice.aux r.layout F w (plans I) J
    pre.attempts pre.route (sources I) pre.stable pre.result pre.first pre.sep r.fields hit
  exact combine w F J r.advice.aux r.layout (price r ok) body frames built
    (enough r ok limits) cost (extract w r ok done)
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskReceipts
