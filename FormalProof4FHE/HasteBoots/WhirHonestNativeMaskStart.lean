module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskReceipts
public import FormalProof4FHE.HasteBoots.WhirHonestNativeAdmission

@[expose] public section
/-! The checked prelude returns the supplied body with the registered multiplicity claims. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskStart
open InputIndexedOracle NativeTranscript
open WhirHonestCompleteCollect (base chosen sampled price)
open WhirHonestQueryInputs (fixed)
open WhirHonestNativeMaskCase (parent anchor)
open WhirHonestNativeMaskReceipts (Issued)
open WhirHonestCompleteIssue (current Static)
open WhirHonestStreamDesign (Request)
open WhirHonestCompleteReceipt (caseAt)
open WhirHonestStreamProfile (profile)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestParentChecked (initial)
open WhirHonestCompleteResponse (budget)
open WhirHonestCompleteStart (Receipts start)
open WhirHonestStreamPrice (cap)
open WhirHonestCompiled (spec)
open WhirForkVerifier (Wire)
open WhirFixedAssignment (Fixed)
noncomputable section

variable (w : World) (u : Fixed) (j : WhirHonestQuerySchedule.Job u)
    {S R : Type} {q g : ℕ} (aux : WhirOodBinding.Auxiliary S R q g) (l : WhirHonestLayout.Layout)
local notation "C" => current w aux l u j
local notation "P" => parent u j w aux l

def attach (f : Wire u.base.k) : Wire u.base.k := {f with mult := (spec C P).claims}

theorem filled (extra : ℕ) (f : Wire u.base.k) (h : Issued w u j aux l extra f) :
    let z := attach w u j aux l f
    z.mult = (spec C P).claims ∧ Receipts w P C z extra := ⟨rfl,h⟩

variable (r : Request) (ok : r.table.ready = true)
local notation "F" => fixed (base r ok)
local notation "J" => chosen r ok w
local notation "B" => r.table.design.c
local notation "I" => initial (profile r.table.design.c) r.table.design.c.fuel r

def wire (f : Wire (B).k) := attach w F J r.advice.aux r.layout f

def Started (f : Wire (B).k) :=
  value I w = some (anchor w r ok,wire w r ok f) ∧
  cost I w + budget (B).fuel (B).k ≤ cap

set_option maxHeartbeats 750000 in
theorem run (pre : Static r ok) (mode : r.install = false) (small : WhirHonestStreamEightyGame.rows r.table)
    (hit : sampled r ok w) (f : Wire (B).k)
    (h : Issued w F J r.advice.aux r.layout (price r ok) f) : Started w r ok f := by
  have frame := filled w F J r.advice.aux r.layout (price r ok) f h
  have eq := WhirHonestNativeAdmission.preserved r ok w
  exact WhirHonestCompleteStart.start r w (anchor w r ok) (profile B) (B).fuel (wire w r ok f) ok
    pre.first mode small hit (caseAt r ok w) rfl eq.1 eq.2 (wire w r ok f) HEq.rfl frame.1 frame.2
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskStart
