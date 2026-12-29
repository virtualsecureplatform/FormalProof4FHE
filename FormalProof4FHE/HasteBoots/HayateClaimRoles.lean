module
public import FormalProof4FHE.HasteBoots.HayateClaimBinding
public import FormalProof4FHE.HasteBoots.HayateClaimSingle
public import FormalProof4FHE.HasteBoots.HayateClaimBatch

@[expose] public section
/-!
# Native bindings for the six readers

A context provides a commitment header and claim. The claim is
checked on each page. Each role generates the public key rows,
packed product equations and lookup specification in the same order.
-/
namespace FormalProof4FHE.HasteBoots.HayateClaimRoles

open HayateLocations (Version count keyCount)
open HayateCircuit (Claim)
open HayateNative (Batch)
open HayateGeometryReader (Main Key)
open HayateNativeReader (Context Rotation Switch)
open HayateSparseReader (fill fillKey)
open HayatePackedReader (gate sums extract project FusedPlan PrefixPlan KeyPlan One16 One17 OneKey)
open HayatePackedCertificates (blind key)
open HayateClaimBinding (Binding Local)
open HayateSubmissions (fusedData prefixData keyData single16 single17 singleKey)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

variable {k g r : ℕ} {A : Type} {v : Version}

def rotate (e start : ℕ) (small : k ≤ 1024) (f : Claim k → A)
    (provide : Context (Main v k × Claim k)) : Context (Rotation (count v k) × A) :=
  fill k (HayateRegistryReader.rotate v k e start
    (HayateGeometryReader.rotate e small (project (fun a b => (a,f b)) provide)))

def switch (e start : ℕ) (small : k ≤ 1024) (f : Claim k → A)
    (provide : Context (Key v k × Claim k)) : Context (Switch (keyCount k) × A) :=
  fillKey k (HayateRegistryReader.switch v k e start
    (HayateGeometryReader.switch e small (project (fun a b => (a,f b)) provide)))

theorem main_local (e start : ℕ) (small : k ≤ 1024) (f : Claim k → A) :
    Local (rotate (v := v) e start small f) := by
  intro z l p q h
  simp only [rotate,fill,HayateRegistryReader.rotate,HayateGeometryReader.rotate,project,h]

theorem key_local (e start : ℕ) (small : k ≤ 1024) (f : Claim k → A) :
    Local (switch (v := v) e start small f) := by
  intro z l p q h
  simp only [switch,fillKey,HayateRegistryReader.switch,HayateGeometryReader.switch,project,h]

variable (prof : Protocol16BlowupProfile)

def fused (b : Batch) (provide : Context (FusedPlan b)) :
    Binding (HayatePublicMessages.main prof b.limits.2.1 b.size) (fusedData (g := g) b) :=
  HayateClaimBinding.bind 0 (HayateNativeReader.fused (g := g) prof b) (blind .fused) _
    (main_local b.bits HayateSchedule.mainEarly.length b.size
      (fun c => (HayatePackedRotation.product .fused b.size,gate c)))
    (HayateClaimBatch.protocol16 prof b) provide

def prefixed (b : Batch) (provide : Context (PrefixPlan b)) :
    Binding (HayatePublicMessages.main prof b.limits.2.2 b.size) (prefixData (g := g) b) :=
  HayateClaimBinding.bind 0 (HayateNativeReader.prefixed (g := g) prof b) (blind .prefixed) _
    (main_local b.bits HayateSchedule.mainEarly.length b.size
      (fun c => (HayatePackedRotation.product .prefixed b.size,sums b.bits c)))
    (HayateClaimBatch.protocol17 prof b) provide

def keys (b : Batch) (size : r ≤ 138*1024+192) (pre : Bool) (provide : Context (KeyPlan v b)) :
    Binding (HayatePublicMessages.key prof size b.size) (keyData (g := g) b) :=
  HayateClaimBinding.bind 1 (HayateNativeReader.switching (g := g) prof b size pre) (key v) _
    (key_local b.bits (HayateSchedule.keyEarly b.gates).length b.size
      (fun c => ((fun i => HayatePackedSwitching.input i (c.handoff i)),
        HayatePackedSwitching.product v b.size,extract c)))
    (fun c => HayateClaimBatch.switching prof b c v size pre) provide

def one16 (provide : Context One16) :
    Binding (HayatePublicMessages.main (r := 162) (k := 1) prof (by decide) (by decide))
      (single16 (g := g)) :=
  HayateClaimBinding.bind 0 (HayateNativeReader.one16 (g := g) prof) (blind .fused) _
    (main_local 0 HayateSingle.mainEarly.length (by decide : 1 ≤ 1024)
      (fun c => (HayatePackedRotation.product .fused (k := 0) (by decide),gate c 0)))
    (HayateClaimSingle.fused prof) provide

def one17 (provide : Context One17) :
    Binding (HayatePublicMessages.main (r := 156) (k := 1) prof (by decide) (by decide))
      (single17 (g := g)) :=
  HayateClaimBinding.bind 0 (HayateNativeReader.one17 (g := g) prof) (blind .prefixed) _
    (main_local 0 HayateSingle.mainEarly.length (by decide : 1 ≤ 1024)
      (fun c => (HayatePackedRotation.product .prefixed (k := 0) (by decide),sums 0 c)))
    (HayateClaimSingle.prefixed prof) provide

def oneKey (size : r ≤ 138*1024+192) (pre : Bool) (provide : Context (OneKey v)) :
    Binding (HayatePublicMessages.key (k := 1) prof size (by decide)) (singleKey (g := g)) :=
  HayateClaimBinding.bind 1 (HayateNativeReader.oneKey (g := g) prof size pre) (key v) _
    (key_local 0 HayateSingle.keyEarly.length (by decide : 1 ≤ 1024)
      (fun c => (HayatePackedSwitching.input (0 : Fin 1) (c.handoff 0),
        HayatePackedSwitching.product v (k := 0) (by decide),extract c 0)))
    (fun c => HayateClaimSingle.switching prof c v size pre) provide

end
end FormalProof4FHE.HasteBoots.HayateClaimRoles
