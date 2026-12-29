module
public import FormalProof4FHE.HasteBoots.HayateRustScript
public import FormalProof4FHE.HasteBoots.HayateClaimPlans

@[expose] public section
/-!
# Messages and checks from one accepted verifier execution

The gate count and stack depth index the two possible product schedules.
Each record keeps its messages on the same four consecutive address lists.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustParts

open InputIndexedOracle (Input World)
open WhirMultiProof (Cache)
open HayateProfiles (Tape)
open HayateHistory (Page)
open HayatePayload (parent)
open HayateLocations (Version keyCount)
open HayateStage (Stage keyBill)
open HayateCircuit (Claim)
open HayateNative (Batch)
open HayateBundles (Tuple)
open HayateRustScript (Read At KeyRead MainRead Established)
open HayateReadProducts (afterMain readProduct readKeys common one)
open HayatePackedSwitching (input product)
open HayatePackedReader (extract)
open HayateMessageRead (both)
open scoped Classical
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 1800000

variable {w : World} {db : Cache} {v : Version} {pre : Bool} {cost k e : ℕ}
    {f h l m : List Input} {b : Batch}

abbrev KeyPacket (k e : ℕ) := HayateGkr.Data (Tuple (keyCount k)) 12 (10+e)
abbrev KeyStage (k : ℕ) := Stage 11 (keyCount k) keyBill

structure OneKey (w : World) (db : Cache) (v : Version) (pre : Bool)
    (f h l m : List Input) (c : Claim 1) (pkt : KeyPacket 1 0) (t : KeyStage 1)
    (q : HayateSingle.Switching cost) : Prop where
  early : Read db f fun i pg =>
    both Prod.mk (some (input (0 : Fin 1) (c.handoff 0)))
      (one (parent pg) (afterMain pre 1 0) (product v (k := 0) (by decide)) (i-8)) =
      some (q.input,HayateDelivered.plain q.product (i-8))
  middle : KeyRead db v 1 0 h pkt
  late : Read db l fun i pg =>
    readProduct (parent pg) ((afterMain pre 1 0).shift 7 1) (extract c 0) i =
      some (HayateDelivered.product q.extract i)
  checks : Established w HayateLookupRequests.key false pkt (At db m 0) f h l m t
    (HayateSingle.switching q)

structure ManyKeys (w : World) (db : Cache) (v : Version) (pre : Bool)
    (f h l m : List Input) (c : Claim b.gates) (pkt : KeyPacket b.gates b.bits)
    (t : KeyStage b.gates) (q : HayateNative.Switching b cost) : Prop where
  early : Read db f fun i pg =>
    let n := (HayateCollect.calls (List.replicate 8 false) b.gates).length
    both Prod.mk (some (fun j => input j (c.handoff j)))
      (common (parent pg) (afterMain pre b.gates b.bits) (product v b.size) (i-n)) =
      some (q.input,HayateDelivered.shared q.shared (i-n))
  middle : KeyRead db v b.gates b.bits h pkt
  late : Read db l fun i pg =>
    readKeys (parent pg) ((afterMain pre b.gates b.bits).shift 7 6) (extract c) i =
      some (HayateDelivered.each 9 (fun j => HayateDelivered.product (q.extracts j)) i)
  checks : Established w HayateLookupRequests.key false pkt (At db m 0) f h l m t
    (HayateNative.keyRole b q)
inductive Switching (w : World) (db : Cache) (v : Version) (pre : Bool) (cost : ℕ)
    (f h l m : List Input) :
    (k e : ℕ) → Claim k → KeyPacket k e → KeyStage k → Prop
  | single {c pkt t} (q : HayateSingle.Switching cost)
    (ok : OneKey w db v pre f h l m c pkt t q) : Switching w db v pre cost f h l m 1 0 c pkt t
  | batch {b : Batch} {c pkt t} (q : HayateNative.Switching b cost)
    (ok : ManyKeys w db v pre f h l m c pkt t q) :
    Switching w db v pre cost f h l m b.gates b.bits c pkt t
open HayateLocations (count)
open HayateStage (mainBill)
open HayateReadProducts (start readGate readGates readPrefix)
open HayatePackedReader (gate sums)
abbrev MainPacket (v : Version) (k e : ℕ) := HayateGkr.Data (Tuple (count v k)) 17 (20+e)
abbrev MainStage (v : Version) (k : ℕ) := Stage 18 (count v k) (mainBill (count v k))
structure OneFused (w : World) (db : Cache) (f h l m : List Input)
    (c : Claim 1) (pkt : MainPacket .fused 1 0) (t : MainStage .fused 1)
    (q : HayateSingle.Fused cost) : Prop where
  early : Read db f fun i pg =>
    one (parent pg) start (HayatePackedRotation.product .fused (k := 0) (by decide)) i =
      some (HayateDelivered.plain q.product i)
  middle : MainRead db .fused 1 0 h pkt
  late : Read db l fun i pg =>
    readGate (parent pg) (start.shift 17 1) (gate c 0) i = some (HayateDelivered.gate q.gate i)
  checks : Established w HayateLookupRequests.main true pkt (At db m 0) f h l m t
    (HayateSingle.fused q)

structure ManyFused (w : World) (db : Cache) (f h l m : List Input)
    (c : Claim b.gates) (pkt : MainPacket .fused b.gates b.bits) (t : MainStage .fused b.gates)
    (q : HayateNative.Fused b cost) : Prop where
  early : Read db f fun i pg =>
    common (parent pg) start (HayatePackedRotation.product .fused b.size) i =
      some (HayateDelivered.shared q.shared i)
  middle : MainRead db .fused b.gates b.bits h pkt
  late : Read db l fun i pg =>
    readGates (parent pg) (start.shift 17 6) (gate c) i =
      some (HayateDelivered.each 37 (fun j => HayateDelivered.gate (q.gates j)) i)
  checks : Established w HayateLookupRequests.main true pkt (At db m 0) f h l m t
    (HayateNative.fusedRole b q)
structure OnePrefix (w : World) (db : Cache) (f h l m : List Input)
    (c : Claim 1) (pkt : MainPacket .prefixed 1 0) (t : MainStage .prefixed 1)
    (q : HayateSingle.Prefixed cost) : Prop where
  early : Read db f fun i pg =>
    one (parent pg) start (HayatePackedRotation.product .prefixed (k := 0) (by decide)) i =
      some (HayateDelivered.plain q.product i)
  middle : MainRead db .prefixed 1 0 h pkt
  late : Read db l fun i pg =>
    readPrefix (parent pg) (start.shift 17 1) (sums 0 c) i = some (HayateDelivered.sums q.gate i)
  checks : Established w HayateLookupRequests.main true pkt (At db m 0) f h l m t
    (HayateSingle.prefixed q)

structure ManyPrefix (w : World) (db : Cache) (f h l m : List Input)
    (c : Claim b.gates) (pkt : MainPacket .prefixed b.gates b.bits) (t : MainStage .prefixed b.gates)
    (q : HayateNative.Prefixed b cost) : Prop where
  early : Read db f fun i pg =>
    common (parent pg) start (HayatePackedRotation.product .prefixed b.size) i =
      some (HayateDelivered.shared q.shared i)
  middle : MainRead db .prefixed b.gates b.bits h pkt
  late : Read db l fun i pg =>
    readPrefix (parent pg) (start.shift 17 6) (sums b.bits c) i =
      some (HayateDelivered.sums q.extra i)
  checks : Established w HayateLookupRequests.main true pkt (At db m 0) f h l m t
    (HayateNative.prefixRole b q)
inductive Rotation (w : World) (db : Cache) (cost : ℕ) (f h l m : List Input) :
    (v : Version) → (k e : ℕ) → Claim k → MainPacket v k e → MainStage v k → Prop
  | single {c pkt t} (q : HayateSingle.Fused cost)
    (ok : OneFused w db f h l m c pkt t q) : Rotation w db cost f h l m .fused 1 0 c pkt t
  | batch {b : Batch} {c pkt t} (q : HayateNative.Fused b cost)
    (ok : ManyFused w db f h l m c pkt t q) :
    Rotation w db cost f h l m .fused b.gates b.bits c pkt t
  | prefixOne {c pkt t} (q : HayateSingle.Prefixed cost)
    (ok : OnePrefix w db f h l m c pkt t q) : Rotation w db cost f h l m .prefixed 1 0 c pkt t
  | prefixMany {b : Batch} {c pkt t} (q : HayateNative.Prefixed b cost)
    (ok : ManyPrefix w db f h l m c pkt t q) :
    Rotation w db cost f h l m .prefixed b.gates b.bits c pkt t
end
end FormalProof4FHE.HasteBoots.HayateRustParts
