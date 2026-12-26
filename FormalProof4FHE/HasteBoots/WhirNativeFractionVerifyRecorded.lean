module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyOnline
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskSend

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyRecorded
open InputIndexedOracle NativeTranscript
open WhirHonestNativeStage (Stage)
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks)
open WhirHonestNativeJob (plan)
open WhirHonestNativeConfig (Context)
open WhirHonestNativeSeed (setup)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeRoute (withHeads)
open WhirGkrTerminal (Data)
open WhirPbsRows (Ciphertext)
open WhirOtp (Memory)
open WhirHonestNativeBlinding (Blinding install)
open WhirHonestNativeRegistry (main)
open WhirStageReader (Spec Package)
open WhirLookupRegistration (Setup)
open WhirHonestNativeMaskInputs (request)
open WhirHonestStreamDesign (Request)
noncomputable section

open WhirHonestNativeBoundPlan (recordHeader)
open WhirHonestNativeRoute (publicDecoder)
open WhirHonestNativeResult (Roots)

open WhirHonestNativeMaskSubmit (Correct generate)
open WhirHonestNativeMaskProver (populated Conditional)
open WhirHonestNativeDispatch (fill)
open WhirHonestNativeSeed (Recipe)
open WhirHonestNativeConfig (build)
open WhirHonestHeader (Header)
open WhirHonestStreamProfile (profile)
open WhirHonestParentChecked (accepted)
open WhirGoldFour (K)
open scoped Classical

variable (t : Trusted) (x y : Ciphertext 728)

variable (c : Context) {b : Tables brSizes} {z : Tables ksSizes}
    (d : Data (br b)) (e : Data (ks z))
    (l : Stage (plan d e).left d 186) (r : Stage (plan d e).right e 25)
    (a first second : Memory)
    (bs : Input × Input) (v : Blinding 186) (u : Blinding 25) (w : World)
    {s t' : Setup} {n m pl pk : ℕ} {bl : Spec pl 186} {dr : Spec pk 25}
    (p : Package bl dr s t' n m 11)
    (rs : Roots) (i : Fin 32265) (mask : ℕ → K)

local notation "L" => install v l
local notation "R" => install u r
local notation "U" => withHeads c d e L R a first second bs
local notation "D" => publicDecoder t x y c d e L R a first second
local notation "H" => recordHeader t x y U rs i w


open WhirHonestNativeMaskSend (send submit)
open WhirHonestNativeMaskBound (Connected Linked)
open WhirHonestNativeMaskRequest (configured)

theorem recorded (links : Connected t x y c d e l r a first second bs v u w p)
    (q : Request)
    (sent : send t x y c d e l r a first second bs v u w p rs i mask = some q) :
    ∃ f g j k,
      let r₀ := configured c d e L R a first second bs f g j k
      submit t x y r₀ w H mask = some q ∧
      ∀ wire, Linked D w (fill (setup t x y r₀) H wire) wire := by
  obtain ⟨slot,valid⟩ := links
  rw [send,dite_eq_left slot] at sent
  unfold populated at sent
  exact ⟨_,_,_,_,sent,valid rs i⟩

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyRecorded
