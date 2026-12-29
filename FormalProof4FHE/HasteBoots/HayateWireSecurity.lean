module
public import FormalProof4FHE.HasteBoots.HayateProfileSecurity
public import FormalProof4FHE.HasteBoots.HayateFixedProfile
public import FormalProof4FHE.HasteBoots.HayateWireRisk

@[expose] public section
/-!
# Protocol 17 with a fixed public NAND program

The verifier compares the selected outputs and validates all
references, even on charged exceptions. The packet decoder builds
each gate's original operand pair from these same references.
The general forms can use the read-only setup driver. The other
two results specialize them to a constant serialized setup.
-/
namespace FormalProof4FHE.HasteBoots.HayateWireSecurity

open HayateProfileResult (check)
open HayateFixedProfile (fixed)
open HayateSetupBytes (Setup)
open HayateWireSelectors (Program)
open HayateWirePacket (Data packet decision)
open HayateWireRisk (Bound bound)
open HayateLoggedReader (rotate switch)
open HayateStatementReader (rotation switching)
open HayateStatementWords (Key)
open HayateByteDomain (D X)
open HayateCircuit (Claim)
open HayateNative (Batch Prefixed Switching)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open HayateClean (Work)
open HayateLong (Circuit)
open HayateCommands (Driver)
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 24500

variable {n g h l i o : ℕ} {S B : Type} [Fintype B] [DecidableEq B]
    (driver : Driver S) (p : Circuit n l B) (steps q : ℕ)
    (init : Work (D n) (X n) B → Digest × S) (verify : S → Prop)
    (domain : 34 ≤ n) (hq : q ≤ 2^64) (cap : steps ≤ 2^40)
    (prof : Protocol16BlowupProfile) (key : Key) (id : Digest) (setup : Setup)

include hq cap

theorem protocol17With (wire : S → InputIndexedOracle.Input) (u : Batch) (prog : Program i u.gates o) (fallback : Claim u.gates)
    (load : S → Data (Prefixed u g) (Switching u h) prof u.rows17 u.gates) :
    Bound prog key load driver p steps q init verify
      (check u.limits.2.2 u.size
        (HayateClaimRoles.prefixed (g := g) prof u
          (rotate u.bits (rotation .prefixed u.gates u.size key)))
        (HayateClaimRoles.keys (g := h) prof u u.limits.2.2 true
          (switch .prefixed u.bits (switching .prefixed u.gates u.size key)))
        true domain .prefixed key u.bits wire fallback
        (packet prog key fallback load)) := by
  exact bound _ _ _ _ _ _ _ _ _ _ fallback
    (HayateProfileSecurity.protocol17 driver p steps q init (decision prog load verify)
      domain hq cap prof key wire u fallback (packet prog key fallback load)).inspected

theorem one17With (wire : S → InputIndexedOracle.Input) (prog : Program i 1 o) (fallback : Claim 1)
    (load : S → Data (HayateSingle.Prefixed g) (HayateSingle.Switching h) prof 156 1) :
    Bound prog key load driver p steps q init verify
      (check (by decide) (by decide)
        (HayateClaimRoles.one17 (g := g) prof
          (rotate 0 (rotation .prefixed 1 (by decide) key)))
        (HayateClaimRoles.oneKey (g := h) prof (by decide : 156 ≤ 138*1024+192) true
          (switch .prefixed 0 (switching .prefixed 1 (by decide) key)))
        true domain .prefixed key 0 wire fallback (packet prog key fallback load)) := by
  exact bound _ _ _ _ _ _ _ _ _ _ fallback
    (HayateProfileSecurity.one17 driver p steps q init (decision prog load verify)
      domain hq cap prof key wire fallback (packet prog key fallback load)).inspected

theorem protocol17 (u : Batch) (prog : Program i u.gates o) (fallback : Claim u.gates)
    (load : S → Data (Prefixed u g) (Switching u h) prof u.rows17 u.gates) :
    Bound prog key load driver p steps q init verify
      (check u.limits.2.2 u.size
        (HayateClaimRoles.prefixed (g := g) prof u
          (rotate u.bits (rotation .prefixed u.gates u.size key)))
        (HayateClaimRoles.keys (g := h) prof u u.limits.2.2 true
          (switch .prefixed u.bits (switching .prefixed u.gates u.size key)))
        true domain .prefixed key u.bits (fixed id setup) fallback
        (packet prog key fallback load)) := by
  exact protocol17With driver p steps q init verify domain hq cap prof key (fixed id setup)
    u prog fallback load

theorem one17 (prog : Program i 1 o) (fallback : Claim 1)
    (load : S → Data (HayateSingle.Prefixed g) (HayateSingle.Switching h) prof 156 1) :
    Bound prog key load driver p steps q init verify
      (check (by decide) (by decide)
        (HayateClaimRoles.one17 (g := g) prof
          (rotate 0 (rotation .prefixed 1 (by decide) key)))
        (HayateClaimRoles.oneKey (g := h) prof (by decide : 156 ≤ 138*1024+192) true
          (switch .prefixed 0 (switching .prefixed 1 (by decide) key)))
        true domain .prefixed key 0 (fixed id setup) fallback (packet prog key fallback load)) := by
  exact one17With driver p steps q init verify domain hq cap prof key (fixed id setup)
    prog fallback load

end
end FormalProof4FHE.HasteBoots.HayateWireSecurity
