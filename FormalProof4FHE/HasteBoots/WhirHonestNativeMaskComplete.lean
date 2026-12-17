module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskStart

@[expose] public section
/-! Preserve the chosen header and obtain the complete lookup receipts at the charged price. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskComplete
open InputIndexedOracle NativeTranscript
open WhirHonestNativeStage (Stage)
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks)
open WhirHonestNativeJob (plan)
open WhirHonestNativeConfig (Context)
open WhirHonestNativeSeed (setup ready settings)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativePhysical (rows)
open WhirHonestNativeRoute (withHeads)
open WhirHonestNativeSelect (select)
open WhirGkrTerminal (Data)
open WhirPbsRows (Ciphertext)
open WhirOtp (Memory)
open WhirHonestNativeBlinding (Blinding install)
open WhirHonestNativeMaskStage (Init put)
open WhirHonestNativeDispatch (fill)
open WhirHonestStreamProfile (profile)
open WhirTableInput (Side)
open WhirHonestHeader (Header)
open WhirForkVerifier (Wire)
open WhirHonestNativePairedWire (left right registry)
open WhirHonestNativeVeilReader (input)
open WhirHonestNativeRegistry (main)
open WhirStageReader (Spec Package)
open WhirLookupRegistration (Setup)
open WhirTableInput (groups payload)
open WhirHonestLoop (Run)
open WhirMainStages (bits)
open WhirHonestNativeMaskInputs (request checks)
open WhirHonestNativeMaskCase (expected actual anchor)
open WhirHonestNativeMaskView (view change)
open WhirHonestCompleteCollect (sampled base)
open WhirHonestCompleteReceipt (caseAt)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestStreamDesign (prepare Request)
noncomputable section

open WhirHonestCompleteStart (Receipts)
open WhirHonestNativeMaskWire (Collected)
open WhirHonestNativeMaskInputs (Filled Prepared)
open WhirHonestNativeMaskReceipts (complete)

def Certified (w : World) (q : Request) (h : Header) (body : Wire q.table.design.c.k) :=
  ∃ ok : q.table.ready = true, (anchor w q ok).prior = h.prior ∧
    WhirHonestNativeMaskStart.Started w q ok body

private theorem sameParent (u : WhirFixedAssignment.Fixed) (j : WhirHonestQuerySchedule.Job u)
    (w : World) {S R : Type} {q g : ℕ} (aux : WhirOodBinding.Auxiliary S R q g)
    (l : WhirHonestLayout.Layout) :
    (WhirHonestNativeMaskCase.parent u j w aux l).prior =
      (WhirHonestNativeReceipts.actual aux l u w j).prior := rfl

set_option maxHeartbeats 1000000 in
private theorem certifyAt (w : World) (q : Request) (h : Header) (body : Wire q.table.design.c.k)
    (ok : q.table.ready = true)
    (ad : ∃ e : q.table.ready = true, WhirHonestStreamEightyGame.rows q.table ∧ q.install = false ∧
      WhirHonestCompleteSize.Limits q e ∧ WhirHonestCompleteIssue.Static q e)
    (ready : ∃ e : q.table.ready = true, WhirHonestNativeJoint.prepared q e w)
    (pair : WhirHonestNativeReceipts.Evidence q ok w body ∧
      (WhirHonestNativeReceipts.parent q ok w).prior = h.prior)
    (le : 150780 ≤ WhirHonestCompleteCost.price (base q ok).c.fuel (base q ok).c.gl +
      WhirHonestCompleteCost.price (base q ok).c.fuel (base q ok).c.gr)
    (done : Collected q w) : Certified w q h body := by
  obtain ⟨_,small,mode,limits,pre⟩ := ad
  obtain ⟨_,sample,_⟩ := ready
  have issued := complete w q ok body pre limits sample pair.1 le done
  exact ⟨ok,(sameParent (WhirHonestQueryInputs.fixed (base q ok)) (WhirHonestCompleteCollect.chosen q ok w)
    w q.advice.aux q.layout).trans pair.2,WhirHonestNativeMaskStart.run w q ok pre mode small sample body issued⟩

variable (t : Trusted) (x y : Ciphertext 728)
    (c : Context) {b : Tables brSizes} {z : Tables ksSizes}
    (d : Data (br b)) (e : Data (ks z))
    (l : Stage (plan d e).left d 186) (r : Stage (plan d e).right e 25)
    (a first second : Memory)
    (bs : Input × Input) (v : Blinding 186) (u : Blinding 25) (w : World)
    {s t' : Setup} {n m pl pk : ℕ} {bl : Spec pl 186} {dr : Spec pk 25}
    (p : Package bl dr s t' n m 11)
    (valid : WhirTableSlots.Valid (main t x y w c.lc) (2^39))
    (h : Header) (body : Wire 11)

local notation "F" => input v a c.profile (WhirHonestNativeMinePlan.Packet.cfg (left p a))
local notation "G" => input u a c.profile (WhirHonestNativeSwitchPacket.Packet.cfg (right p a))
local notation "B" => WhirHonestNativePairedCheck.first t x y c w p a v valid
local notation "K" => WhirHonestNativePairedCheck.second t x y c w p a u
local notation "L" => install v l
local notation "R" => install u r

local notation "Q" => request t x y c d e l r a first second bs v u w p valid h body
local notation "U" => withHeads c d e L R a first second bs
local notation "ok" => WhirHonestNativeMaskRequest.admitted t x y c d e L R a first second bs F G B K h body

local notation "S" => select t x y c d e L R a first second

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
theorem certify (choice : bs = value S w) (hit : sampled (setup t x y U) (ready t x y U) w)
    (filled : Filled t x y c d e l r a first second bs v u w p valid h body)
    (prepared : Prepared t x y c d e l r a first second bs v u w p valid h body)
    (done : Collected Q w) : Certified w Q h body := by
  exact certifyAt w Q h body ok filled.1 prepared
    (WhirHonestNativeMaskHeads.written t x y c d e L R a first second bs F G B K
      w choice h body hit) WhirHonestNativePairedCheck.priceSum.ge done

def Delivered := ∃ valid : WhirTableSlots.Valid (main t x y w c.lc) (2^39),
  ∀ head proof, WhirHonestNativeMaskInputs.Filled t x y c d e l r a first second bs v u w p valid head proof ∧
    WhirHonestNativeMaskInputs.Prepared t x y c d e l r a first second bs v u w p valid head proof ∧
    Collected (request t x y c d e l r a first second bs v u w p valid head proof) w ∧
    Certified w (request t x y c d e l r a first second bs v u w p valid head proof) head proof ∧
    ∀ parent, ∃ obs, Run w (checks t x y c d e l r a first second bs v u w p valid head proof
      parent) () obs ∧ obs.length ≤ 150780

theorem deliver (choice : bs = value S w) (hit : sampled (setup t x y U) (ready t x y U) w)
    (src : expected w (setup t x y U) (ready t x y U) = view p)
    (pass : WhirHonestNativePairedCheck.Verified t x y c w p a v u) :
    Delivered t x y c d e l r a first second bs v u w p := by
  obtain ⟨slot,all⟩ := WhirHonestNativeMaskWire.deliver t x y c d e l r a first second bs v u w p hit src pass
  refine ⟨slot,fun head proof => ?_⟩
  obtain ⟨filled,prepared,done,checks⟩ := all head proof
  exact ⟨filled,prepared,done,certify t x y c d e l r a first second bs v u w p slot head proof
    choice hit filled prepared done,checks⟩
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskComplete
