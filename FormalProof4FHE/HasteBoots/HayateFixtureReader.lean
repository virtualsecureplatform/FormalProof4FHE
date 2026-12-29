module
public import FormalProof4FHE.HasteBoots.HayateFixtureData

@[expose] public section
/-!
# Exactness of the exported statement checker

The public payloads are read with the same exact codecs as the
proof. The two roles must satisfy all public comparisons together.
Each accepted export determines unique decoded contents.
-/
namespace FormalProof4FHE.HasteBoots.HayateFixtureReader

open InputIndexedOracle (Input)
open NativeRootMessage (Digest)
open TranscriptFrame (Frame)
open HayateLocations (Version)
open HayateParentBytes (Primary Secondary direct name secondary firstBorrow lastBorrow
  readMain readKey)
open HayateSetupBytes (Roots roots expected)
open HayateParentRoots (rotation switching)
open HayateFrameCheck (GateIO)
open HayatePayload (atSlot)
open HayatePublicClaim (validated repeated)
open HayateStatementWords (sent value)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
set_option maxHeartbeats 2100000
set_option maxRecDepth 24500
open HayateFixtureData (Data Contents trailer agrees Matches)

variable (v : Version) {k : ℕ} (small : k ≤ 1024) (b : Data k)

def read : Option (Contents v k) :=
  (readMain v k small b.stream).bind fun x =>
  (readKey v k small b.stream).bind fun y =>
  (trailer b v 2 (by decide) firstBorrow).bind fun front =>
  (trailer b v 12 (by decide) lastBorrow).bind fun back =>
  (HayateFixtureOrder.read v k b.digest b.header b.positions b.rejected).bind fun pair =>
    let r : Contents v k := ⟨x,y,front,back,pair.1,pair.2⟩
    if agrees b r then some r else none

theorem exact (r : Contents v k) :
    read v small b = some r ↔ Matches b r small := by
  simp only [read,Option.bind_eq_some_iff,HayateParentBytes.main_exact,HayateParentBytes.key_exact,
    HayateFixtureData.late]
  constructor
  · rintro ⟨x,hx,y,hy,d,hd,e,he,⟨p,j⟩,order,ok⟩
    split at ok
    · next a =>
      cases Option.some.inj ok
      exact ⟨hx,hy,hd,he,(HayateFixtureOrder.correct _ _ _ _ _ _ _ _).mp order,
        (HayateFixtureData.agreement _ _).mp a⟩
    contradiction
  rintro ⟨hx,hy,hd,he,order,ok⟩
  refine ⟨r.x,hx,r.y,hy,r.front,hd,r.back,he,(r.profile,r.start),
    (HayateFixtureOrder.correct _ _ _ _ _ _ _ _).mpr order,?_⟩
  exact ite_eq_left ((HayateFixtureData.agreement b r).mpr ok)

theorem unique {x y : Contents v k} (a : Matches b x small) (c : Matches b y small) :
    x = y := Option.some.inj (((exact v small b x).mpr a).symm.trans ((exact v small b y).mpr c))

end FormalProof4FHE.HasteBoots.HayateFixtureReader
