module
public import FormalProof4FHE.HasteBoots.HayateClaimReader

@[expose] public section
/-!
# Phase readers parameterized only by the claim and the commitment context

These definitions specialize the packed reader to a fixed claim. A
successful scan of a role suffices to derive its public certificate.
-/
namespace FormalProof4FHE.HasteBoots.HayateClaimPlans

open HayateLocations (Version)
open HayateCircuit (Claim Reading)
open HayateNative (Batch)
open HayateGeometryReader (Main Key)
open HayateNativeReader (Context)
open HayateClaimReader (main key)
open HayatePackedReader (gate sums extract)
open HayateHistory (Page)
open HayateRole (Role)
open HayateRolePrefix (Early Late)
open HayateStagePrefix (Format)
open HayateAffine (Public)
open HayateCertified (Certificate)
open HayateRebase (Update result)
open HayateSubmissions (Fields)
open HayatePublicMessages (Contents)
open HayateReadPhases (Parts)
open HayateReadSlots (Scanned)
open scoped Classical
noncomputable section

variable {v : Version} {b : Batch}

def fused (c : Claim b.gates) (head : Context (Main .fused b.gates)) :
    Context (HayateNativeReader.FusedPlan b) :=
  main b.bits HayateSchedule.mainEarly.length b.size c head fun x =>
    (HayatePackedRotation.product .fused b.size,gate x)

def prefixed (c : Claim b.gates) (head : Context (Main .prefixed b.gates)) :
    Context (HayateNativeReader.PrefixPlan b) :=
  main b.bits HayateSchedule.mainEarly.length b.size c head fun x =>
    (HayatePackedRotation.product .prefixed b.size,sums b.bits x)

def keys (c : Claim b.gates) (head : Context (Key v b.gates)) :
    Context (HayateNativeReader.KeyPlan b) :=
  key b.bits (HayateSchedule.keyEarly b.gates).length b.size c head fun x =>
    ((fun i => HayatePackedSwitching.input i (x.handoff i)),
      HayatePackedSwitching.product v b.size,extract x)

def one16 (c : Claim 1) (head : Context (Main .fused 1)) : Context HayateNativeReader.One16 :=
  main 0 HayateSingle.mainEarly.length (by decide) c head fun x =>
    (HayatePackedRotation.product .fused (k := 0) (by decide),gate x 0)

def one17 (c : Claim 1) (head : Context (Main .prefixed 1)) : Context HayateNativeReader.One17 :=
  main 0 HayateSingle.mainEarly.length (by decide) c head fun x =>
    (HayatePackedRotation.product .prefixed (k := 0) (by decide),sums 0 x)

def oneKey (c : Claim 1) (head : Context (Key v 1)) : Context HayateNativeReader.OneKey :=
  key 0 HayateSingle.keyEarly.length (by decide) c head fun x =>
    (HayatePackedSwitching.input (0 : Fin 1) (x.handoff 0),
      HayatePackedSwitching.product v (k := 0) (by decide),extract x 0)

variable {P A X Y : Type} {k r d g j n : ℕ} {bs xs ys : List Bool}
    {goal : Claim k → Prop} {role : P → Role r d g j n bs X Y xs ys}
    {h : Reading role goal} {cert : Certificate h}
    {u : Update cert} {front : Early role} {back : Late role}
    {fmt : Format d r bs} {s : Contents fmt} {f : Fields u front back}

def Derives (slot : ℕ) (run : Page → A → Parts s f) (provide : Context A)
    (c : Claim k) (pub : Public r) :=
  ∀ p l, Scanned s f slot run provide p l → cert.check pub p (result (role p) l True).x c

end
end FormalProof4FHE.HasteBoots.HayateClaimPlans
