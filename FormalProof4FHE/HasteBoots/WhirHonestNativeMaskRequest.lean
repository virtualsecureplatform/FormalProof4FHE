module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskStage
public import FormalProof4FHE.HasteBoots.WhirHonestNativeRoute

@[expose] public section
/-! Populate a native request with both mask readers and the generated main sides. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskRequest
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
noncomputable section

variable (t : Trusted) (x y : Ciphertext 728)
    (c : Context) {b : Tables brSizes} {z : Tables ksSizes}
    (d : Data (br b)) (e : Data (ks z))
    (l : Stage (plan d e).left d 186) (r : Stage (plan d e).right e 25)
    (a first second : Memory)
    (bs : Input × Input) (f g : Init) (left : Side 41) (right : Side 25)

def configured := withHeads {c with left := left, right := right} d e (put l f) (put r g)
  a first second bs

local notation "V" => configured c d e l r a first second bs f g left right
local notation "U" => withHeads c d e l r a first second bs

def send (h : Header) (body : Wire 11) := fill (setup t x y V) h body
variable (h : Header) (body : Wire 11)
local notation "Q" => send t x y c d e l r a first second bs f g left right h body

theorem admitted : (Q).table.ready = true := ready t x y V

theorem unchanged : profile (Q).table.design.c = profile (U).c ∧
    (Q).table.design.claim = (setup t x y U).table.design.claim := ⟨rfl,rfl⟩

theorem sides : (Q).table.design.c.left = left ∧ (Q).table.design.c.right = right :=
  ⟨rfl,rfl⟩

theorem initialized (xs : Input) :
    (((Q).table.design.c.l.base xs).init = f xs) ∧
    (((Q).table.design.c.z.base xs).init = g xs) := ⟨rfl,rfl⟩
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskRequest
