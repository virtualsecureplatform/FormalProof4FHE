module
public import FormalProof4FHE.HasteBoots.WhirHonestNativePairedWire
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskView
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveReceipts

@[expose] public section
/-! Factor the actual wire audit through the two registered reader and message pairs. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskCheck
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestNativeMaskView (Side view change)
open WhirMainStages (bits Machine)
open WhirRootRegistration (root packets)
open WhirTableInput (groups payload)
open WhirForkExecution (next Check)
open WhirAuxFork (Parent)
open WhirHonestAdaptiveReceipts (checks)
open WhirHonestNativeMaskStage (Init)
open WhirLogSelection (Case)
noncomputable section

variable {k q rl rr gl gr : ℕ} (pow18 : Bool) (pr : Digest) (fuel : ℕ)
    (x y : Machine k q) (lc rc : Digest) (l : WhirTableInput.Side gl)
    (r : WhirTableInput.Side gr) (hl : 0 < gl) (hr : 0 < gr) (p : Parent)

def verify (s : Side rl × Side rr) : Check Unit :=
  next (WhirMainWire.verify lc fuel pr (bits pow18) x s.1.cfg s.1.msg _
    (payload l rl hl p)) fun _ =>
    WhirMainWire.verify rc fuel pr (bits pow18) y s.2.cfg s.2.msg _ (payload r rr hr p)

theorem actual (c : Case) (bl : 0 < c.gl) (dr : 0 < c.gr) :
    checks c bl dr p = verify c.pow18 c.d c.fuel c.x c.y c.lc c.rc c.left c.right bl dr p
      (view (packets c.reg p)) := rfl

variable {br ks : WhirLookupRegistration.Setup} {n m pl pk : ℕ}
    {b : WhirStageReader.Spec pl 186} {d : WhirStageReader.Spec pk 25}
    (pkg : WhirStageReader.Package b d br ks n m k) (f g : Init)

theorem updated : view (packets
    (WhirHonestNativePairedWire.constant (WhirHonestNativePairedWire.replaceRows pkg f g)) p) =
      change f g (view pkg) := rfl
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskCheck
