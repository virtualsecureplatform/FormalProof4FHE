module
public import FormalProof4FHE.HasteBoots.WhirPooledRegistration
public import FormalProof4FHE.HasteBoots.WhirPooledScan

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPooledPost
open InputIndexedOracle MeasureTheory
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeConfig (Context)
open WhirDynamicScript (Salt Bank Slot Op Reply issued bytes invalid bit)
open WhirDynamicGame (Entry Registry Realization Game advance decideReply)
open WhirDynamicLocal (packet decoder outage)
open WhirDynamicBinding (matchesPair)
open WhirDynamicCharge (price fault)
open WhirDynamicTrace (debit Failure)
open WhirHonestAdaptivePlan (value cost)
open WhirMultiFeedback (check)
open WhirMultiInteraction (view)
open WhirMultiObserve (Seen branch)
open WhirMultiComplete (Job)
open WhirMultiRegistration (Public)
open WhirHonestStreamEightyPublic (correct)
open OracleProgram (Program)
open WhirPooledLedger (bill alert fee problem admission)
open WhirPooledAverage (mean unitCost unitRate)
open WhirMultiRead (Tape)
open WhirDynamicScript (Plan)
open scoped Classical
noncomputable section

open WhirPooledAction (Focus)
open WhirPooledVisible (visible)
open WhirDynamicLocal (Packet)
open WhirPooledAverage (online)

variable (t : Trusted) (c : Context) {n : ℕ} (z : Realization n)
    (i : Fin n) (s : Salt) (B : Bank)

def replace (x : Tape) := Function.update z i (s,Function.update B s x)

theorem mapTape : Measurable (replace z i s B) := by
  unfold replace
  fun_prop

variable (j : Job) (f : Reply → Game n) (d : Registry n) (W : ℕ)

def next (p : Packet) := Function.update d i (some (j,s,p.1))

def loss (x : Tape) :=
  let p := packet t c j x.1
  alert t c (replace z i s B x) i (f (issued s p)) (next i s j d p) W

def debit (x : Tape) :=
  let p := packet t c j x.1
  bill t c (replace z i s B x) (f (issued s p)) (next i s j d p) W i

theorem seen :
    Measurable (debit t c z i s B j f d W) ∧
    MeasurableSet {x | loss t c z i s B j f d W x} := by
  have h : Seen (fun x : Tape => packet t c j x.1) :=
    fun p => measurable_fst (WhirDynamicLocal.visible t c j p)
  constructor
  · apply measurable_to_countable
    intro y
    exact branch h (fun p x =>
      bill t c (replace z i s B x) (f (issued s p)) (next i s j d p) W i =
        debit t c z i s B j f d W y)
      (fun p => mapTape z i s B ((visible t c i _ _ W).1 _))
  · exact branch h (fun p x =>
      alert t c (replace z i s B x) i (f (issued s p)) (next i s j d p) W)
      (fun p => mapTape z i s B (visible t c i _ _ W).2)

theorem post (plan : Plan) (hi : W ≤ 2^48) :
    (law.prod law) {x | let p := packet t c j x.1
                        outage t c j p.1 (plan s p) x.2 ∨ loss t c z i s B j f d W x} ≤
      mean (law.prod law) (fun x => 2 + debit t c z i s B j f d W x) * unitRate := by
  obtain ⟨md,mh⟩ := seen t c z i s B j f d W
  refine WhirPooledRegistration.activate t c j s plan _ _ md mh ?_
  intro v
  let p := packet t c j v
  let a : Focus n := ⟨i,s,j,p.1,z,B,v⟩
  let V := decoder t c j p.1
  let g := f (issued s p)
  let d' := next i s j d p
  have live : d' a.i = a.entry := Function.update_self _ _ _
  exact online V.profile V.parse V.size (WhirPooledScan.scan t c a g d' W)
    (fun w => debit t c z i s B j f d W (v,w)) (fun w => loss t c z i s B j f d W (v,w))
    (fun w => WhirPooledScan.simulation t c a w d' g W live)
    (md.comp measurable_prodMk_left)
    (fun w => (WhirPooledLedger.cap t c (a.world w) i g d' W).trans hi)

end
end FormalProof4FHE.HasteBoots.WhirPooledPost
