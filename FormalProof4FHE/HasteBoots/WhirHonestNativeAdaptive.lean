module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeLeading
public import FormalProof4FHE.HasteBoots.WhirHonestNativeBoundPlan

@[expose] public section
/-! The decoder can choose the stage recipe from the leading branch replies.
The choice function is fixed before the oracle is sampled. The full
record is then checked using that recipe, including its stage replies. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeAdaptive
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirHonestNativeLeading (select selected)
open WhirHonestNativeRecord (issue start)
open WhirHonestNativeCertificate (decode filled)
open WhirHonestNativeBoundPlan (send recordHeader)
open WhirHonestNativeSelection (forRequest)
open WhirHonestNativePublic (Trusted verifier message envelope)
open WhirHonestNativeSeed (Recipe setup ready settings)
open WhirHonestNativeResult (binding)
open WhirHonestAdaptivePlan (value)
open WhirHonestStreamDesign (Request)
open WhirHonestCompleteCollect (base sampled)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestQueryPhases (task derive)
open WhirHonestQuerySchedule (build stage)
open WhirHonestPhaseReplay (Log log)
open WhirHonestJointHistory (produce)
open WhirHonestFourRoots (Roots)
open WhirHonestStreamProfile (profile)
open WhirAuxFork (Parent key)
open WhirForkVerifier (Wire)
open WhirPbsRows (Ciphertext)
open OracleProgram (Program)
noncomputable section

private theorem captured (a : WhirFixedAssignment.Fixed)
    (ps : NativeRootMessage.Digest → WhirHonestPackageRun.InputPlan a)
    (room : ∀ i, WhirHonestRegistryPlacement.Within a i (ps i).base)
    (fields : Roots → WhirHonestCommitPlan.Fields a.base.index a.base.k)
    (init : Program Roots) (w : World) :
    let q := fun rs => log (produce a.base.d a.base.fuel (task a ps fields rs))
    let rest := fun rs => WhirHonestQueryPhases.trace a ps room (task a ps fields rs)
    select q (value (WhirHonestNativeRecord.emit init rest) w) =
      some (value init w,value (q (value init w)) w) :=
  selected init (fun rs => log (produce a.base.d a.base.fuel (task a ps fields rs)))
    (fun rs xs =>
      let j := task a ps fields rs
      log (stage a (derive a (produce a.base.d a.base.fuel j) (build a ps room j) xs))) w

variable (r : Request) (ok : r.table.ready = true)
local notation "u" => fixed (base r ok)
local notation "jobs" => plans (base r ok)

def branch (rs : Roots) :=
  log (produce (u).base.d (u).base.fuel (task u jobs r.fields rs))

def entry (w : World) :=
  let rs := value (start r ok) w
  (rs,value (branch r ok rs) w)

theorem leading (w : World) :
    select (branch r ok) (value (issue r ok) w) = some (entry r ok w) :=
  captured u jobs (space (base r ok)) r.fields (start r ok) w

variable (t : Trusted) (x y : Ciphertext 728)
    (pre : Roots → Program Log) (choose : Roots × Log → Option Recipe)

def restore (bs : Input) : Option WhirFixedAssignment.Fixed := do
  let e ← select pre bs
  let v ← choose e
  decode (setup t x y v) (ready t x y v) bs

variable (v : Recipe)
local notation "R" => setup t x y v
local notation "yes" => ready t x y v
local notation "P" => verifier t v.c x y v.aux

def decoder := WhirHonestNativeDecoder.parse P (restore t x y pre choose)

theorem checked {X : Type} (q : Program X) (route : X → Request) :
    law (WhirHonestParentChecked.forged (profile v.c) (decoder t x y pre choose v) 9 q route) ≤
      1 / 2^80 := by
  have h := WhirHonestNativeDecoder.sound P (restore t x y pre choose) q route
    (v.budget.le.trans (by decide))
  change law (WhirHonestParentChecked.forged (profile v.c) (decoder t x y pre choose v)
    v.c.fuel q route) ≤ _ at h
  rwa [v.fuel] at h

variable (roots : WhirHonestNativeResult.Roots) (cursor : Fin 32265) (w : World) (g : Wire v.c.k)
local notation "A" => forRequest w (send t x y v roots cursor w g) yes

private theorem restoreHit (bs : Input) (a : WhirFixedAssignment.Fixed)
    (rs : Roots × Log) (first : select pre bs = some rs) (found : choose rs = some v)
    (last : decode R yes bs = some a) : restore t x y pre choose bs = some a := by
  simp only [restore,first,Option.bind_eq_bind,Option.bind_some,found,last]

theorem decoded (same : pre = branch R yes) (found : choose (entry R yes w) = some v)
    (hit : sampled R yes w) (z : Parent)
    (prior : z.prior = (recordHeader t x y v roots cursor w).prior) :
    decoder t x y pre choose v (key v.c.d z) =
      some (WhirHonestDecoderCase.specialize
        (WhirPbsAssignment.request (WhirFixedAssignment.assignment A)) z) := by
  have back := restoreHit t x y pre choose v (value (issue R yes) w) A (entry R yes w)
    ((congrArg (fun q => select q (value (issue R yes) w)) same).trans (leading R yes w))
    found (filled R yes w (recordHeader t x y v roots cursor w) g (settings t x y v).first hit)
  exact WhirHonestNativeDecoder.roundtrip P (restore t x y pre choose)
    (message t v.c x y v.aux) (envelope t v.c x y v.aux (binding t x y roots))
    z (value (issue R yes) w) A prior back rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeAdaptive
