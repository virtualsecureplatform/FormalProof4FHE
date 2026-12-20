module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionObservePopulated

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionObserveSend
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
open InputIndexedOracle Filter Topology
open WhirSharedMachine (shared)
open WhirHonestAdaptivePlan (value)
open OracleProgram (Program)
open WhirMultiObserve (Seen)
open scoped Classical
noncomputable section

variable {A B : Type}

open WhirNativeFractionObserveStable (Stable program vector constant stream octets)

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
    (bs : Input × Input) (v : Blinding 186) (u : Blinding 25)
    {s t' : Setup} {n m pl pk : ℕ} {bl : Spec pl 186} {dr : Spec pk 25}
    (p : Package bl dr s t' n m 11)
    (rs : Roots) (i : Fin 32265) (mask : ℕ → K)

open WhirNativeFractionObserveTables (registry)
open WhirNativeFractionObserveHeader (recorded)
open WhirNativeFractionObservePopulated (filled)
open WhirNativeFractionObserveSubmit (submission FixedRequest)
open WhirHonestNativeMaskSend (send)

local notation "U" => withHeads c d e (install v l) (install u r) a first second bs

set_option maxRecDepth 4096 in
theorem sent :
    FixedRequest (fun w => send t x y c d e l r a first second bs v u w p rs i mask) := by
  intro w
  have tab := registry t x y c.lc w
  by_cases valid : WhirTableSlots.Valid (main t x y w c.lc) (2^39)
  · have h := recorded t x y U rs i w
    have f := filled t x y c d e l r a first second bs v u p w valid
    have s := submission t x y (populated t x y c d e l r a first second bs v u w p valid)
      (recordHeader t x y U rs i w) mask w
    filter_upwards [tab,h,f,s] with q eq eh ef es
    have vq : WhirTableSlots.Valid (main t x y q c.lc) (2^39) := by rwa [eq]
    simp only [send,dite_eq_left vq,dite_eq_left valid,ef vq,eh,es]
  · filter_upwards [tab] with q eq
    have vq : ¬WhirTableSlots.Valid (main t x y q c.lc) (2^39) := by rwa [eq]
    simp only [send,dite_eq_right vq,dite_eq_right valid]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionObserveSend
