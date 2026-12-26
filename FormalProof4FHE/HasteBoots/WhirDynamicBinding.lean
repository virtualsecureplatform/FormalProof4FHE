module
public import FormalProof4FHE.HasteBoots.WhirDynamicScript

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirDynamicBinding
open MeasureTheory InputIndexedOracle
open WhirMultiRead (Tape)
open WhirMultiObserve (Seen branch)
open WhirMultiRegistration (Public install)
open WhirMultiNative (good verifier)
open WhirMultiComplete (Job loss)
open WhirMultiHonest (Choice)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeConfig (Context)
open WhirHonestAdaptivePlan (cost value)
open WhirMultiInteraction (Strategy succeeds view)
open WhirMultiService (work)
open OracleProgram (Program)
open scoped Classical
noncomputable section
open WhirDynamicLocal (publish outage decoder)

open WhirHonestStreamDesign (Request)
open WhirPbsRows (Ciphertext)
open WhirHonestNativeMaskProtocol (send)
open WhirHonestParentChecked (accepted)
variable (t : Trusted) (j : Job)

def statement (o : Ciphertext 728) : WhirPbsRelation.Claim :=
  ⟨1024,by infer_instance,728,by decide,8,13,8,5,1,t.key,(j.x,j.y),o⟩

def matchesPair (q : Request) := ∃ o, q.table.design.claim = statement t j o

variable (c : Context) (p : Public) (plan : Program Choice) (w : World)

def delivered :=
  let d := value plan w
  let v := decoder t c j p
  ∃ h : good t j.x j.y p, WhirMultiSchedule.prepared t c j p w h ∧
    ∃ q, send (install t p) j.x j.y p.2.2.1 p.2.2.2
    c j.mem j.first j.second j.m j.tail j.u h d.roots d.cursor d.vec w = some q ∧
    matchesPair t j q ∧ accepted v.profile v.parse 9 q w

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem honest (small : cost plan w ≤ 2^46) (ok : ¬ outage t c j p plan w) :
    delivered t j c p plan w := by
  obtain ⟨h,pre,q,eq,yes⟩ := WhirDynamicLocal.deliver t c j p plan w small ok
  refine ⟨h,pre,q,eq,?_,yes⟩
  simp only [send,WhirHonestNativeMaskSender.send,WhirHonestNativeMaskSender.fromJob,
    WhirHonestNativeMaskSend.send] at eq
  split at eq
  · obtain ⟨f,_,rfl⟩ := Option.map_eq_some_iff.mp eq
    exact ⟨_,rfl⟩
  · contradiction

end
end FormalProof4FHE.HasteBoots.WhirDynamicBinding
