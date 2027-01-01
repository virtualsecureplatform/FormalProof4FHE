module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceDocumentSingle

@[expose] public section
/-! Construct registered pairs of circuit inputs for each projected PBS suite. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateLocations (Version count keyCount)
open HayateMultiplicity (Counts Provided fill)
open HayateMultiplicity renaming Valid → CountsValid, codec → countsCodec
open HayateLookupSources (rotationPlan switchingPlan)
open HayateBundles (Tuple)
open HayatePayload (Stream message atSlot)
open HayateProductTree renaming Path → TreePath
open HayateRegistry (Registry)
open HayateLookupRoutes (Routes)
open HayateLookupRequests (Spec)
open HayateStack (roundOuter)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

variable {v : Version} {r d g n k e j s : ℕ}
open HayateHadamard (Factor)
open HayateAtomic (V)
open HayateNative (Batch Product FusedGate)
open Circuit (Statement)
open HayatePackedReader (gate sums extract)
variable {t : ℕ} {b : Batch}

open ByteOracle.Xof.Deferred.Packed (Suite)

namespace Documents
variable {left : Circuit.Replay.Rotation k} {right : Circuit.Replay.Key k}

/-- Public task descriptions and one multiplicity page reconstructed
before the two scripts run. Registration holds for every outcome. -/
structure Pair (cfg : Suite left right) (c : Statement k) where
  page : Stream
  front : left.P
  back : right.P
  rotation : ∀ z, left.register front z c page
  switching : ∀ z, right.register back z c page

def many16 (c : Statement b.gates) (tab : Tables .fused b.gates b.bits) (data : Fused b) :
    Pair (Suite.protocol16 b (b.gates*54) (b.gates*25)) c :=
  ⟨tab.page,data.body c tab,data.shared.body c tab,
    data.registered c tab,data.shared.registered c tab⟩

def many17 (c : Statement b.gates) (tab : Tables .prefixed b.gates b.bits) (data : Prefixed b) :
    Pair (Suite.protocol17 b (b.gates*54) (b.gates*25)) c :=
  ⟨tab.page,data.body c tab,data.shared.body c tab,
    data.registered c tab,data.shared.registered c tab⟩

def one16 (c : Statement 1) (tab : Tables .fused 1 0) (data : Single) :
    Pair (Suite.one16 54 25) c :=
  ⟨tab.page,data.fused c tab,data.switching c tab,
    data.fused_registered c tab,data.switching_registered c tab⟩

def one17 (c : Statement 1) (tab : Tables .prefixed 1 0) (data : Single) :
    Pair (Suite.one17 54 25) c :=
  ⟨tab.page,data.prefixed c tab,data.switching c tab,
    data.prefixed_registered c tab,data.switching_registered c tab⟩

theorem Pair.register {cfg : Suite left right} {c : Statement k} (p : Pair cfg c)
    (z : Notice.Outcome left) (z' : Notice.Outcome right) :
    left.register p.front z c p.page ∧ right.register p.back z' c p.page :=
  ⟨p.rotation _,p.switching _⟩

end Documents

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
