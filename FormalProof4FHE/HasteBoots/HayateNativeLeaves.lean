module
public import FormalProof4FHE.HasteBoots.HayateLeafPages

@[expose] public section
/-!
# Leaf equations suffice in all six logged PQ128 readers
-/
namespace FormalProof4FHE.HasteBoots.HayateNativeLeaves

open HayateProfiles (Tape)
open HayateLocations (Version)
open HayateCircuit (Claim)
open HayateNative (Batch Fused Prefixed Switching fusedRole prefixRole keyRole)
open HayateAuthenticated (Main Key)
open HayateLoggedReader (Primary Secondary)
open HayateParameterLog (Parameters)
open HayateLeafPages (Pages exposed rotation switching)
open HayatePackedReader (gate sums extract)
open WhirMultiProof (Cache)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000

variable {prof : Protocol16BlowupProfile} {pr : Parameters} {r g : ℕ}
    {db : Cache} {l : List Tape} {v : Version}

theorem fused (b : Batch) (m : Main prof b.rows16) (w : Key prof b.gates)
    (p : Fused b g) {a : Primary .fused b.gates} {c : Claim b.gates}
    (ok : Pages HayateLookupRequests.main true (HayateLoggedReader.fused (g := g) prof pr b a) (m,w) p c db l) :
    HayateLeafPages.MainAt (ver := .fused) (e := b.bits) (k := b.gates)
      (fusedRole b) p m w b.limits.2.1 b.size l := by
  let f := fun c : Claim b.gates => (HayatePackedRotation.product .fused b.size,gate c)
  have read := exposed (slot := 0)
    (HayateClaimRoles.fused (g := g) prof b (HayateLoggedReader.rotate b.bits a))
    (HayateLoggedReader.main b.size pr b.bits a) (HayateNativeReader.fused prof b)
    (HayateViewContext.rotate b.bits HayateSchedule.mainEarly.length b.size f a) rfl ok
  exact rotation (ver := .fused) (e := b.bits) (ctx := a) (fn := f)
    (fields := HayateSubmissions.fusedData (g := g) b) m w
    (HayateNativeReader.fused prof b) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) b.fits (HayateLookupPoint.multiple b).1.symm ok.1 read

theorem prefixed (b : Batch) (m : Main prof b.rows17) (w : Key prof b.gates)
    (p : Prefixed b g) {a : Primary .prefixed b.gates} {c : Claim b.gates}
    (ok : Pages HayateLookupRequests.main true (HayateLoggedReader.prefixed (g := g) prof pr b a) (m,w) p c db l) :
    HayateLeafPages.MainAt (ver := .prefixed) (e := b.bits) (k := b.gates)
      (prefixRole b) p m w b.limits.2.2 b.size l := by
  let f := fun c : Claim b.gates => (HayatePackedRotation.product .prefixed b.size,sums b.bits c)
  have read := exposed (slot := 0)
    (HayateClaimRoles.prefixed (g := g) prof b (HayateLoggedReader.rotate b.bits a))
    (HayateLoggedReader.main b.size pr b.bits a) (HayateNativeReader.prefixed prof b)
    (HayateViewContext.rotate b.bits HayateSchedule.mainEarly.length b.size f a) rfl ok
  exact rotation (ver := .prefixed) (e := b.bits) (ctx := a) (fn := f)
    (fields := HayateSubmissions.prefixData (g := g) b) m w
    (HayateNativeReader.prefixed prof b) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) b.fits (HayateLookupPoint.multiple b).1.symm ok.1 read

theorem keys (b : Batch) (m : Main prof r) (w : Key prof b.gates)
    (size : r ≤ 138*1024+192) (pre : Bool) (p : Switching b g)
    {a : Secondary b.gates} {c : Claim b.gates}
    (ok : Pages HayateLookupRequests.key false (HayateLoggedReader.keys (g := g) prof pr v b size pre a) (m,w) p c db l) :
    HayateLeafPages.KeyAt (e := b.bits) (k := b.gates) v
      (keyRole b) p m w size b.size l := by
  let f := fun c : Claim b.gates => ((fun i => HayatePackedSwitching.input i (c.handoff i)),
    HayatePackedSwitching.product v b.size,extract c)
  have read := exposed (slot := 1) (HayateClaimRoles.keys (g := g) prof b size pre
    (HayateLoggedReader.switch v b.bits a)) (HayateLoggedReader.key b.size v pr b.bits a)
    (HayateNativeReader.switching prof b size pre)
    (HayateViewContext.switch v b.bits (HayateSchedule.keyEarly b.gates).length b.size f a) rfl ok
  exact switching (ver := v) (e := b.bits) (ctx := a) (fn := f)
    (fields := HayateSubmissions.keyData (g := g) b) m w
    (HayateNativeReader.switching prof b size pre) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) b.fits (HayateLookupPoint.multiple b).2.symm ok.1 read

theorem one16 (m : Main prof 162) (w : Key prof 1)
    (p : HayateSingle.Fused g) {a : Primary .fused 1} {c : Claim 1}
    (ok : Pages HayateLookupRequests.main true (HayateLoggedReader.one16 (g := g) prof pr a) (m,w) p c db l) :
    HayateLeafPages.MainAt (ver := .fused) (e := 0) (k := 1)
      HayateSingle.fused p m w (by decide) (by decide) l := by
  let f := fun c : Claim 1 =>
    (HayatePackedRotation.product .fused (k := 0) (by decide),gate c 0)
  have read := exposed (slot := 0)
    (HayateClaimRoles.one16 (g := g) prof (HayateLoggedReader.rotate 0 a))
    (HayateLoggedReader.main (by decide) pr 0 a) (HayateNativeReader.one16 prof)
    (HayateViewContext.rotate 0 HayateSingle.mainEarly.length (by decide) f a) rfl ok
  exact rotation (ver := .fused) (e := 0) (ctx := a) (fn := f)
    (fields := HayateSubmissions.single16 (g := g)) m w
    (HayateNativeReader.one16 prof) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (by decide) rfl ok.1 read

theorem one17 (m : Main prof 156) (w : Key prof 1)
    (p : HayateSingle.Prefixed g) {a : Primary .prefixed 1} {c : Claim 1}
    (ok : Pages HayateLookupRequests.main true (HayateLoggedReader.one17 (g := g) prof pr a) (m,w) p c db l) :
    HayateLeafPages.MainAt (ver := .prefixed) (e := 0) (k := 1)
      HayateSingle.prefixed p m w (by decide) (by decide) l := by
  let f := fun c : Claim 1 =>
    (HayatePackedRotation.product .prefixed (k := 0) (by decide),sums 0 c)
  have read := exposed (slot := 0)
    (HayateClaimRoles.one17 (g := g) prof (HayateLoggedReader.rotate 0 a))
    (HayateLoggedReader.main (by decide) pr 0 a) (HayateNativeReader.one17 prof)
    (HayateViewContext.rotate 0 HayateSingle.mainEarly.length (by decide) f a) rfl ok
  exact rotation (ver := .prefixed) (e := 0) (ctx := a) (fn := f)
    (fields := HayateSubmissions.single17 (g := g)) m w
    (HayateNativeReader.one17 prof) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (by decide) rfl ok.1 read

theorem oneKey (m : Main prof r) (w : Key prof 1) (size : r ≤ 138*1024+192)
    (pre : Bool) (p : HayateSingle.Switching g) {a : Secondary 1} {c : Claim 1}
    (ok : Pages HayateLookupRequests.key false (HayateLoggedReader.oneKey (g := g) prof pr v size pre a) (m,w) p c db l) :
    HayateLeafPages.KeyAt (e := 0) (k := 1) v HayateSingle.switching p m w size (by decide) l := by
  let f := fun c : Claim 1 => (HayatePackedSwitching.input (0 : Fin 1) (c.handoff 0),
    HayatePackedSwitching.product v (k := 0) (by decide),extract c 0)
  have read := exposed (slot := 1) (HayateClaimRoles.oneKey (g := g) prof size pre
    (HayateLoggedReader.switch v 0 a)) (HayateLoggedReader.key (by decide) v pr 0 a)
    (HayateNativeReader.oneKey prof size pre)
    (HayateViewContext.switch v 0 HayateSingle.keyEarly.length (by decide) f a) rfl ok
  exact switching (ver := v) (e := 0) (ctx := a) (fn := f)
    (fields := HayateSubmissions.singleKey (g := g)) m w
    (HayateNativeReader.oneKey prof size pre) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (by decide) rfl ok.1 read

end
end FormalProof4FHE.HasteBoots.HayateNativeLeaves
