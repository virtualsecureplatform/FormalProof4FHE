module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionObserveSender

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionObserveProtocol
open WhirHonestNativePublic (Trusted)
open WhirHonestStreamDesign (Request)
open WhirConcreteV13Profile (config)
open WhirConcreteV13Protocol (Pair Pads job guarded register prove verify)
open WhirDynamicScript (Salt Slot Reply bit invalid)
open WhirDynamicLocal (Packet packet roots decoder)
open WhirDynamicBinding (matchesPair)
open WhirMultiFeedback (check)
open InputIndexedOracle Filter Topology
open WhirSharedMachine (shared)
open WhirHonestAdaptivePlan (value)
open OracleProgram (Program)
open WhirMultiObserve (Seen)
open scoped Classical
noncomputable section

variable {A B : Type}

open WhirNativeFractionObserveStable (Stable program vector constant stream octets)

open WhirNativeFractionObserveSubmit (FixedRequest)

variable (t : Trusted) (a : Pads) (p : Pair)

/-- Once registration is fixed, the online proof and each verification
depend on a finite set of answers in a neighborhood of each world. -/
def atPacket (r : Packet) (w : World) : Option Request :=
  let j := job a p
  guarded (WhirMultiNative.good t j.x j.y r.1) (fun h =>
    WhirHonestNativeMaskProtocol.send (WhirMultiRegistration.install t r.1)
      p.1 p.2 r.1.2.2.1 r.1.2.2.2
      config j.mem j.first j.second j.m j.tail j.u h (roots r)
      0 (fun i => WhirOtp.pad (a 8) (4*i)) w)

theorem byPacket (x : Slot) : prove t a p x = atPacket t a p (register t a p x) (x.2 x.1).2 :=
  rfl

set_option maxRecDepth 4096 in
theorem proof (r : Packet) : FixedRequest (atPacket t a p r) := by
  by_cases ok : WhirMultiNative.good t (job a p).x (job a p).y r.1
  · unfold atPacket
    simp only [guarded,dite_eq_left ok]
    unfold WhirHonestNativeMaskProtocol.send
    exact WhirNativeFractionObserveSender.sender _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · unfold atPacket
    simp only [guarded,dite_eq_right ok]
    exact fun _ => Eventually.of_forall fun _ => rfl

def test (r : Packet) (q : Request) (w : World) :=
  let v := decoder t config (job a p) r.1
  if matchesPair t (job a p) q then bit (value (check v.profile v.parse q) w)
  else bit false

theorem byTest (x : Slot) (q : Request) :
    verify t a p x q = test t a p (register t a p x) q (x.2 x.1).2 := rfl

theorem decision (r : Packet) (q : Request) : Stable (test t a p r q) := by
  let v := decoder t config (job a p) r.1
  by_cases ok : matchesPair t (job a p) q
  · unfold test
    simp only [ite_eq_left ok]
    exact (program (check v.profile v.parse q)).map bit
  · unfold test
    simp only [ite_eq_right ok]
    exact constant _

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionObserveProtocol
