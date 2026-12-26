module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyEdited

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyAdmitted
open InputIndexedOracle NativeTranscript
open WhirHonestNativeSeed (Recipe setup ready settings)
open WhirHonestNativePublic (Trusted)
open WhirPbsRows (Ciphertext)
open WhirHonestNativeDispatch (fill)
open WhirHonestCompleteCollect (base chosen)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestNativeMaskIssue (available proof answered issued)
open WhirHonestNativeMaskBound (Linked)
open WhirHonestNativeMaskAccept (accept Answered)
open WhirHonestNativeSelection (edit)
open WhirHonestCompleteResponse (rows)
open WhirHonestHeader (Header)
open WhirHonestParentChecked (accepted)
open WhirHonestStreamProfile (profile)
open WhirGoldFour (K)
open WhirForkVerifier (Wire)
open WhirHonestStreamDesign (Request)
noncomputable section

variable (t : Trusted) (x y : Ciphertext 728) (u : Recipe) (w : World)
    (h : Header)
local notation "R" => setup t x y u
local notation "ok" => ready t x y u
local notation "F" => fixed (base R ok)
local notation "J" => chosen R ok w


open WhirHonestNativeMaskSubmit (updated answeredAt)
open WhirNativeFractionVerifyEdited (played)
open WhirNativeFractionVerifyReplay (ReadAt readAt)
variable (parse : Input → Option WhirPbsCase.Request) (f : Wire u.c.k)
local notation "Q" => fill R h f
local notation "Edited" => edit F h f J

theorem voted (link : Linked parse w Q f)
    (yes : answered w F Edited (rows u.c) (R).layout f) :
    accepted (profile u.c) parse u.c.fuel Q w :=
  accept parse w Q f link ok (answeredAt t x y u w h f yes)

theorem recalled (link : Linked parse w Q f)
    (yes : accepted (profile u.c) parse u.c.fuel Q w) :
    played w F Edited (rows u.c) (R).layout f := by
  have pass := readAt parse w Q f link ok yes
  rw [← updated w R ok (settings t x y u).first h f]
  exact pass

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyAdmitted
