module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeChoose

@[expose] public section
/-! The public branch schedule and the decoder are independent of the
two stage headers, even though the strict stage replay uses both. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeRoute
open InputIndexedOracle NativeTranscript
open WhirHonestNativeStage (Stage seed)
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks)
open WhirHonestNativeJob (plan)
open WhirHonestNativeConfig (Context build)
open WhirHonestNativeHeaders (prepare kept updated)
open WhirHonestNativeAnchor (attach)
open WhirHonestNativeSeed (Recipe setup ready)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeAdaptive (branch entry decoder)
open WhirHonestNativeChoose (raw generateFor pre choose chosen)
open WhirHonestProducerPair (generate)
open WhirHonestEncodedRecipe (recipe)
open WhirHonestFourRoots (Roots)
open WhirHonestPhaseReplay (log)
open WhirHonestAdaptivePlan (value)
open WhirHonestNativeRecord (start)
open WhirGkrTerminal (Data)
open WhirPbsRows (Ciphertext)
open WhirOtp (Memory)
noncomputable section

variable (t : Trusted) (x y : Ciphertext 728)
    (c : Context) {b : Tables brSizes} {z : Tables ksSizes}
    (d : Data (br b)) (e : Data (ks z))
    (l : Stage (plan d e).left d 186) (r : Stage (plan d e).right e 25)
    (a first second : Memory) (bs : Input × Input)

def withHeads := build c d e (attach l bs.1) (attach r bs.2) a first second
local notation "V" => withHeads c d e l r a first second bs
local notation "R" => setup t x y V
local notation "ok" => ready t x y V
local notation "F" => pre c d e l r a first second
local notation "C" => choose c d e l r a first second
local notation "initial" => build c d e l r a first second

theorem same (rs : Roots) : generateFor V rs = generateFor initial rs := by
  change generate c.profile 9 1 a (updated d e l r first second bs) c.fields rs
    (plan d e).left (plan d e).right = generate c.profile 9 1 a
      (recipe (seed d e l r first second)) c.fields rs (plan d e).left (plan d e).right
  have h := kept d e l r first second bs
  unfold generate WhirHonestProducerPair.br WhirHonestProducerPair.ks
  rw [h.1,h.2.1,h.2.2.1]
  rfl

theorem schedule : F = branch R ok := by
  rw [raw]
  funext rs
  exact congrArg log (same c d e l r a first second bs rs).symm

theorem selected (w : World) :
    C (entry R ok w) =
      value (prepare c d e l r a first second (value (start R ok) w)) w := by
  unfold entry
  rw [← schedule t x y c d e l r a first second bs]
  exact chosen c d e l r a first second w _

theorem fixed : decoder t x y F C V = decoder t x y F C initial := rfl

open WhirHonestNativeBoundPlan (recordHeader send)
open WhirHonestNativeSelection (forRequest)
open WhirHonestStreamProfile (profile)

def publicDecoder := decoder t x y F C initial

theorem checked {X : Type} (q : OracleProgram.Program X)
    (route : X → WhirHonestStreamDesign.Request) :
    law (WhirHonestParentChecked.forged (profile (initial).c)
      (publicDecoder t x y c d e l r a first second) 9 q route) ≤ 1 / 2^80 :=
  WhirHonestNativeAdaptive.checked t x y F C initial q route

theorem decoded (w : World)
    (emitted : value (prepare c d e l r a first second (value (start R ok) w)) w = some V)
    (hit : WhirHonestCompleteCollect.sampled R ok w)
    (roots : WhirHonestNativeResult.Roots) (cursor : Fin 32265)
    (g : WhirForkVerifier.Wire (V).c.k) (z : WhirAuxFork.Parent)
    (prior : z.prior = (recordHeader t x y V roots cursor w).prior) :
    publicDecoder t x y c d e l r a first second (WhirAuxFork.key c.profile z) =
      some (WhirHonestDecoderCase.specialize (WhirPbsAssignment.request
        (WhirFixedAssignment.assignment (forRequest w (send t x y V roots cursor w g) ok))) z) := by
  unfold publicDecoder
  rw [← fixed t x y c d e l r a first second bs]
  exact WhirHonestNativeAdaptive.decoded t x y F C V roots cursor w g
    (schedule t x y c d e l r a first second bs)
    ((selected t x y c d e l r a first second bs w).trans emitted) hit z prior

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeRoute
