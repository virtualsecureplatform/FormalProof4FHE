module
public import FormalProof4FHE.HasteBoots.HayateOpeningHeader

@[expose] public section
/-!
# The six native readers preserve the source layout

Each result quantifies over an arbitrary public statement reader.
The equality follows from the decoder, without an additional check.
-/
namespace FormalProof4FHE.HasteBoots.HayateNativeHeaders

open HayateLocations (Version)
open HayateCircuit (Claim)
open HayateNative (Batch)
open HayateLoggedReader (Primary Secondary rotate switch)
open HayateOpeningHeader (From main key rotation switching)
open HayatePackedReader (gate sums extract)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 23500

variable {prof : Protocol16BlowupProfile} {r g : ℕ} {v : Version}

theorem fused (b : Batch) (a : Primary .fused b.gates) :
    From (HayateClaimRoles.fused (g := g) prof b (rotate b.bits a)) a (main b.size) := by
  let f := fun c : Claim b.gates => (HayatePackedRotation.product .fused b.size,gate c)
  exact rotation (e := b.bits) (start := HayateSchedule.mainEarly.length)
    _ _ f (HayateNativeReader.fused prof b) rfl (fun _ _ => rfl)

theorem prefixed (b : Batch) (a : Primary .prefixed b.gates) :
    From (HayateClaimRoles.prefixed (g := g) prof b (rotate b.bits a)) a (main b.size) := by
  let f := fun c : Claim b.gates => (HayatePackedRotation.product .prefixed b.size,sums b.bits c)
  exact rotation (e := b.bits) (start := HayateSchedule.mainEarly.length)
    _ _ f (HayateNativeReader.prefixed prof b) rfl (fun _ _ => rfl)

theorem keys (v : Version) (b : Batch) (size : r ≤ 138*1024+192) (pre : Bool)
    (a : Secondary b.gates) :
    From (HayateClaimRoles.keys (g := g) prof b size pre (switch v b.bits a)) a (key b.size) := by
  let f := fun c : Claim b.gates => ((fun i => HayatePackedSwitching.input i (c.handoff i)),
    HayatePackedSwitching.product v b.size,extract c)
  exact switching (ver := v) (e := b.bits) (start := (HayateSchedule.keyEarly b.gates).length)
    _ _ f (HayateNativeReader.switching prof b size pre) rfl (fun _ _ => rfl)

theorem one16 (a : Primary .fused 1) :
    From (HayateClaimRoles.one16 (g := g) prof (rotate 0 a)) a (main (by decide)) := by
  let f := fun c : Claim 1 =>
    (HayatePackedRotation.product .fused (k := 0) (by decide),gate c 0)
  exact rotation (e := 0) (start := HayateSingle.mainEarly.length)
    _ _ f (HayateNativeReader.one16 prof) rfl (fun _ _ => rfl)

theorem one17 (a : Primary .prefixed 1) :
    From (HayateClaimRoles.one17 (g := g) prof (rotate 0 a)) a (main (by decide)) := by
  let f := fun c : Claim 1 =>
    (HayatePackedRotation.product .prefixed (k := 0) (by decide),sums 0 c)
  exact rotation (e := 0) (start := HayateSingle.mainEarly.length)
    _ _ f (HayateNativeReader.one17 prof) rfl (fun _ _ => rfl)

theorem oneKey (v : Version) (size : r ≤ 138*1024+192) (pre : Bool) (a : Secondary 1) :
    From (HayateClaimRoles.oneKey (g := g) prof size pre (switch v 0 a)) a (key (by decide)) := by
  let f := fun c : Claim 1 => (HayatePackedSwitching.input (0 : Fin 1) (c.handoff 0),
    HayatePackedSwitching.product v (k := 0) (by decide),extract c 0)
  exact switching (ver := v) (e := 0) (start := HayateSingle.keyEarly.length)
    _ _ f (HayateNativeReader.oneKey prof size pre) rfl (fun _ _ => rfl)

end
end FormalProof4FHE.HasteBoots.HayateNativeHeaders
