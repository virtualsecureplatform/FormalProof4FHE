module
public import FormalProof4FHE.HasteBoots.HayateLookupLog
public import FormalProof4FHE.HasteBoots.HayateClaimRoles
public import FormalProof4FHE.HasteBoots.HayateProjectionGuard

@[expose] public section
/-!
# Readers using the actual hash log

The context no longer supplies a function for stack or slot replies.
It supplies the header and the parameter identifiers. The acceptance
check looks up the relevant preimages in the log and compares the
ordered opening requests with the native plan. The terminal vectors
must match those requests. It checks the lookup matrix at the point
from earlier tapes and the gate projection against the completed
child. All inputs come from the current page and the role history.
-/
namespace FormalProof4FHE.HasteBoots.HayateLoggedReader

open HayateLocations (Version)
open HayateNative (Batch)
open HayateCircuit (Claim)
open HayateProfiles (Tape)
open HayateHistory (Page)
open HayateNativeReader (Context)
open HayateParameterLog (Parameters)
open HayateRecordedNames (Main Key)
open HayateDigestLog (asked logged)
open HayateXofReader (Verifier)
open HayateArchive (book cache)
open InputIndexedOracle (World)
open WhirMultiProof (Cache)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000

variable {k r n g : ℕ} {v : Version}
abbrev Primary (v : Version) (k : ℕ) := Context (Main v k × Claim k)
abbrev Secondary (k : ℕ) := Context (Key k × Claim k)

def rotate (e : ℕ) (a : Primary v k) : Context (HayateGeometryReader.Main v k × Claim k) :=
  fun z l => (a z l).map fun h => (h.1.plan e z,h.2)

def switch (v : Version) (e : ℕ) (a : Secondary k) :
    Context (HayateGeometryReader.Key v k × Claim k) :=
  fun z l => (a z l).map fun h => (h.1.plan v e z,h.2)

def mainOrder (e : ℕ) (l : List Tape) (small : k ≤ 1024) (a : Main v k) (z : Page) :=
  let p := HayateGeometryPlans.rotation v k small a.header
  HayateStageView.Ordered p a.matrix true z
    (HayateStageOrder.rotation v k (HayateStageView.equal p)) ∧
    HayateTerminalRecovery.Guard p v k a.matrix true z ∧
    HayateProjectionGuard.Guard p v k e a.matrix true z l

def keyOrder (e : ℕ) (l : List Tape) (small : k ≤ 1024) (v : Version) (a : Key k) (z : Page) :=
  let p := HayateGeometryPlans.switching k small a.header
  HayateStageView.Ordered p a.matrix false z
    (HayateStageOrder.switching v k (HayateStageView.equal p)) ∧
    HayateTerminalRecovery.Guard p v k a.matrix false z ∧
    HayateProjectionGuard.Guard p v k e a.matrix false z l

/-- The parameter receipts are checked on the completed verifier log.
    A public page carries the WHIR context only once the instance
    frame has arrived. No earlier reader has to predict it. -/
def rotationLog (test : HayateDigestLog.Test) (p : Parameters) (e : ℕ)
    (h : Main v k) (z : Page) :=
  ∃ inner outer, HayateLookupLog.rotation test p e
    { h with inner := inner, header := { h.header with context := outer } } z ∧
    (HayatePayload.atSlot (HayatePayload.child z) "HasteBoots LiftWHIR multi-root v3" 0 ≠ none →
      h.header.context = outer)

def switchingLog (test : HayateDigestLog.Test) (v : Version) (p : Parameters) (e : ℕ)
    (h : Key k) (z : Page) :=
  ∃ ctx, HayateLookupLog.switching test v p e
    { h with header := { h.header with context := ctx } } z ∧
    (HayatePayload.atSlot (HayatePayload.child z) "WHIR shared multi-root instance v2" 0 ≠ none →
      h.header.context = ctx)

def main (small : k ≤ 1024) (p : Parameters) (e : ℕ) (a : Primary v k) (old : Cache)
    (c : Claim k) (z : Page) (l : List Tape) :=
  ∃ h, a z l = some (h,c) ∧ rotationLog (logged old) p e h z ∧ mainOrder e l small h z

def key (small : k ≤ 1024) (v : Version) (p : Parameters) (e : ℕ) (a : Secondary k) (old : Cache)
    (c : Claim k) (z : Page) (l : List Tape) :=
  ∃ h, a z l = some (h,c) ∧ switchingLog (logged old) v p e h z ∧ keyOrder e l small v h z

variable {S : Type} (m : Verifier n S) (w : World) (u : S) (t : ℕ)
    {e : ℕ} {c : Claim k} {p : Parameters} {z : Page} {l : List Tape}

theorem rotation (small : k ≤ 1024) (a : Primary v k) :
    main small p e a (cache (book m w u t)) c z l ↔
      ∃ h, a z l = some (h,c) ∧ rotationLog (asked m w u t) p e h z ∧ mainOrder e l small h z := by
  simp only [main,rotationLog,HayateLookupLog.main_receipt]

theorem switching (small : k ≤ 1024) (a : Secondary k) :
    key small v p e a (cache (book m w u t)) c z l ↔
      ∃ h, a z l = some (h,c) ∧ switchingLog (asked m w u t) v p e h z ∧ keyOrder e l small v h z := by
  simp only [key,switchingLog,HayateLookupLog.key_receipt]

theorem main_opened (small : k ≤ 1024) (pos : 0 < k) (a : Main v k)
    (ok : mainOrder e l small a z) {x : HayateReadOpening.Entry (HayateLocations.count v k)}
    (sent : HayateDeferredParser.readEntry (HayateGeometryPlans.rotation v k small a.header)
      a.matrix true k z = some x) :
    HayateStageLimits.Main (HayateGeometryPlans.rotation v k small a.header) v k x.1 z :=
  HayateStageLimits.main (HayateGeometryPlans.rotation_plan _ _) pos ok.1 sent

theorem key_opened (small : k ≤ 1024) (a : Key k) (ok : keyOrder e l small v a z)
    {x : HayateReadOpening.Entry (HayateLocations.keyCount k)}
    (sent : HayateDeferredParser.readEntry (HayateGeometryPlans.switching k small a.header)
      a.matrix false k z = some x) :
    HayateStageLimits.Key (HayateGeometryPlans.switching k small a.header) v k x.1 z :=
  HayateStageLimits.key (HayateGeometryPlans.switching_plan _ _) ok.1 sent

variable (prof : Protocol16BlowupProfile) (params : Parameters)

def fused (b : Batch) (a : Primary .fused b.gates) :=
  (HayateClaimRoles.fused (g := g) prof b (rotate b.bits a)).restrict (main b.size params b.bits a)

def prefixed (b : Batch) (a : Primary .prefixed b.gates) :=
  (HayateClaimRoles.prefixed (g := g) prof b (rotate b.bits a)).restrict (main b.size params b.bits a)

def keys (v : Version) (b : Batch) (size : r ≤ 138*1024+192) (pre : Bool) (a : Secondary b.gates) :=
  (HayateClaimRoles.keys (g := g) prof b size pre (switch v b.bits a)).restrict
    (key b.size v params b.bits a)

def one16 (a : Primary .fused 1) :=
  (HayateClaimRoles.one16 (g := g) prof (rotate 0 a)).restrict (main (by decide) params 0 a)

def one17 (a : Primary .prefixed 1) :=
  (HayateClaimRoles.one17 (g := g) prof (rotate 0 a)).restrict (main (by decide) params 0 a)

def oneKey (v : Version) (size : r ≤ 138*1024+192) (pre : Bool) (a : Secondary 1) :=
  (HayateClaimRoles.oneKey (g := g) prof size pre (switch v 0 a)).restrict (key (by decide) v params 0 a)

end
end FormalProof4FHE.HasteBoots.HayateLoggedReader
