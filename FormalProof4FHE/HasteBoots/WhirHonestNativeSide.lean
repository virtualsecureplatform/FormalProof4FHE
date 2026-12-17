module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeRead

@[expose] public section
/-! Build the checked side directly from the source polynomials and the stage message. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeSide
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestNativeSymbols (Source polys opened mask)
open WhirHonestNativeTables (Shape make commitments boundRoots)
open WhirHonestNativeRead (stored)
open WhirHonestNativeRows (Issued encoded)
open WhirHonestNativeFold (fold)
open WhirHonestNativeVeil (otp wire)
open WhirHonestCompleteTables (src)
open WhirHonestCompleteSupply (covered)
open WhirHonestCompletePayload (produce)
open WhirHonestCompleteConstruct (Generated)
open WhirTableInput (Side passes parsed test_iff)
open WhirStageReader (Spec Message)
open WhirTableWire (Layout layout Payload)
open WhirMainInner (Readers)
open WhirAuxFork (Parent)
noncomputable section

variable {S R : Type} {q g m p r : ℕ} (pr : Digest) (grind : g = 17 ∨ g = 18)
    (base : Readers S R q) (ctx : Digest) (fuel : ℕ)
    (cfg : Spec p r) (msg : Message cfg) (w : World) (a : Source r) (s : Shape m r)

local notation "L" => make s w ctx (opened a s)
local notation "t" => msg.out.fold.xs

def row := fold t a.mask (polys a).rows
def batch := otp t a.pad a.pads
def veil := wire t a.tail (polys a).tails

def side (fallback : Payload (L).tables) : Side m where
  tables := fun _ => (L).tables
  cap := (L).cap
  data := fun _ => (produce pr grind base ctx fuel cfg msg w L (opened a s) (mask a)
    (row cfg msg a) (batch cfg msg a) (veil cfg msg a)).getD fallback

theorem checked (fallback : Payload (L).tables) (d : Digest) :
    passes (side pr grind base ctx fuel cfg msg w a s fallback) r d = true :=
  (test_iff (L).tables (L).cap r).mpr ⟨(L).valid,(L).total⟩

theorem generated (fallback : Payload (L).tables) (z : Parent) (log : List Observation)
    (h : Issued (polys a) pr cfg msg)
    (sub : covered pr grind base ctx fuel cfg msg (layout L) (src L (opened a s) (mask a))
      (row cfg msg a) w log) :
    Generated pr grind base ctx fuel cfg msg w log
      (side pr grind base ctx fuel cfg msg w a s fallback) z := by
  refine ⟨checked pr grind base ctx fuel cfg msg w a s fallback _,opened a s,mask a,
    row cfg msg a,batch cfg msg a,veil cfg msg a,fallback,⟨h.suffix,h.pad⟩,?_,?_,sub,rfl⟩
  · exact commitments s w ctx (opened a s) (mask a)
  · exact encoded (polys a) (layout L) (src L (opened a s) (mask a)) pr cfg msg w
      (boundRoots s w ctx (opened a s) (mask a)) (stored a s w ctx) h

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeSide
