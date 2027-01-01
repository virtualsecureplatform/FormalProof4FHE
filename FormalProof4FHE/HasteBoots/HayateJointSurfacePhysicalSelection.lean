module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePhysicalSwitching

@[expose] public section
/-! Read the unique untransformed lookup question at the stage chosen by the Rust schedule. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateGoldSix (K)
open HayateLocations (Version keyCount)
open HayateDesign (Setup)
open InputIndexedOracle (World)
open HayateDeferredLayout (empty sub)
open HayateDeferredStages (queries ntt stages)
open HayateSourceSelection (Listed)
open HayateStageView (equal)
open HayateGateProjection (whereAt)
open HayateStack (roundOuter)
open HayateScalarQuery (Broadcast)
open Feedback (contribution)
open Circuit.Replay.Sheet (address)
open HayateRustCalls (Value)
open Notice.Headers (Session)
open HayateFlow (Cursor)
open Wire (Bytes)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

namespace Physical
variable {α : Type} {r k e : ℕ} {v : Version} {b : Bool} {a : Setup} {w : World}
    {obj : Setup → Bool → Value α} {h : Session v k} {start : Cursor}
    {regs : ArgumentsAt α} {xs : List Bytes} {o : Opening r}

def position (b : Bool) (k : ℕ) := HayateTerminalMessages.start b k + 2

def question (o : Opening r) (b : Bool) (k : ℕ) : HayateDeferredBytes.Question :=
  HayateDeferredLayout.item (sub o.request.stages.claim.2.1 (position b k)) 0 empty

def response (o : Opening r) (v : Version) (b : Bool) (k g j : ℕ) :=
  sub (sub (sub o.request.stages.claim.2.2 (position b k))
    (whereAt o.request.plan v b k g j)) 0

theorem selected (schedule : Notice.RoleReader.scheduled v k b o.request o.proof) :
    let u := o.request.stages.source o.proof
    ∃ s : HayateDeferredStages.Slot u, s.val = position b k ∧ Listed u s v b k ∧
      (queries u s).val = [question o b k] ∧ (ntt u s).isSome = false := by
  let u := o.request.stages.source o.proof
  have order : HayateStageView.raw u = HayateSourceOrder.requests v b k (equal o.request.plan) :=
    schedule
  have hit := HayateSourceOrder.lookup o.request.plan v b k
  rw [← order,HayateStageView.raw] at hit
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hit
  rw [List.getElem_ofFn] at eq
  obtain ⟨ord,len,plain⟩ := HayateStageOrder.Request.mk.inj eq
  let s : HayateDeferredStages.Slot u := ⟨position b k,by simpa only [position,List.length_ofFn] using lt⟩
  refine ⟨s,rfl,ord,?_,plain⟩
  change (queries u s).val.length = 1 at len
  change (queries u s).val = [HayateDeferredLayout.item (queries u s) 0 empty]
  obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp len
  rw [HayateDeferredLayout.item,hx]
  rfl

end Physical

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
