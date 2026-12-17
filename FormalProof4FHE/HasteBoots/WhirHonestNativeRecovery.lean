module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeShared

@[expose] public section
/-! One fixed decoder for the honest adaptive record and the adversary.
This proves recovery of the request, before downstream proof checks. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeRecovery
open InputIndexedOracle NativeTranscript
open WhirHonestNativeStage (Stage seed)
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks)
open WhirHonestNativeJob (plan)
open WhirHonestNativeConfig (Context build)
open WhirHonestNativeSeed (Recipe setup ready settings)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeRoute (withHeads)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestNativeRecord (start)
open WhirHonestFourRoots (Roots)
open WhirGkrTerminal (Data)
open WhirPbsRows (Ciphertext)
open WhirOtp (Memory)
open OracleProgram (Program)

open MeasureTheory
open WhirHonestNativeShared (chosen Success)
open WhirHonestNativeSelect (select)
open WhirHonestNativeRoute (publicDecoder)
open WhirHonestNativeBoundPlan (recordHeader send)
open WhirHonestNativeSelection (forRequest)
open WhirHonestNativeJoint (prepared)
open WhirHonestStreamProfile (profile)
noncomputable section

variable (t : Trusted) (x y : Ciphertext 728)
    (c : Context) {b : Tables brSizes} {z : Tables ksSizes}
    (d : Data (br b)) (e : Data (ks z))
    (l : Stage (plan d e).left d 186) (r : Stage (plan d e).right e 25)
    (a first second : Memory)
local notation "D" => publicDecoder t x y c d e l r a first second
local notation "S" => select t x y c d e l r a first second
variable (w : World)
local notation "U" => chosen t x y c d e l r a first second w
local notation "ok" => ready t x y U

def Recovered :=
  ∀ (roots : WhirHonestNativeResult.Roots) (cursor : Fin 32265)
    (g : WhirForkVerifier.Wire (U).c.k),
    let msg := send t x y U roots cursor w g
    prepared msg ok w ∧ ∀ z : WhirAuxFork.Parent,
      z.prior = (recordHeader t x y U roots cursor w).prior →
      D (WhirAuxFork.key c.profile z) =
        some (WhirHonestDecoderCase.specialize (WhirPbsAssignment.request
          (WhirFixedAssignment.assignment (forRequest w msg ok))) z)

theorem recover (h : Success t x y c d e l r a first second w) :
    Recovered t x y c d e l r a first second w := by
  intro roots cursor g msg
  exact ⟨h.all (recordHeader t x y U roots cursor w) g,
    WhirHonestNativeRoute.decoded t x y c d e l r a first second (value S w) w
      h.header h.sample roots cursor g⟩

theorem fixed :
    law {u | ¬ Recovered t x y c d e l r a first second u} ≤ 1 / 2^128 ∧
    ∀ {X : Type} (q : Program X) (route : X → WhirHonestStreamDesign.Request),
      law (WhirHonestParentChecked.forged
        (profile (build c d e l r a first second).c) D 9 q route) ≤ 1 / 2^80 := by
  refine ⟨(measure_mono ?_).trans (WhirHonestNativeShared.bound t x y c d e l r a first second),
    fun q route => WhirHonestNativeRoute.checked t x y c d e l r a first second q route⟩
  exact fun u bad h => bad (recover t x y c d e l r a first second u h)

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeRecovery
