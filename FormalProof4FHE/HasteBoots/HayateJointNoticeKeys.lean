module
public import FormalProof4FHE.HasteBoots.HayateJointNoticeTrace
public import FormalProof4FHE.HasteBoots.HayateJointBankTrust

@[expose] public section
/-! Instantiate key authentication for an arbitrary accepted deferred
directory using the key tables from the public parent setup. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign NativeFields
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open HayateProfiles (Tape)
open HayateCubic (Pool)
open HayateBundles (Tuple)
open HayateGkr (Output)
open HayateHistory (Page)
open HayateBranches (announced)
open NativeBatch.Engine.Context (before circuit ReaderConfig)
open Joint.Early (Header Display)
open Circuit Circuit.Replay
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1024

namespace Notice
variable {i : Fin 6} {k : ℕ} {goal : Circuit.Statement k → Prop} {task : Spec i k goal}
    {a : Setup}

open HayatePayload (Stream parent child)
open HayateReadPhases (Registry mid middle)
open HayateMultiplicity (Provided)
open HayateGkrMessages (Sent)
variable {f : Fields task}
open HayatePayload (atSlot)
open HayateRepresentable (serial mapped taken)
open HayateReadProducts (start afterMain one common readGate readPrefix readProduct readKeys readGates)
open HayatePackedMessages (Offset Posted)
open HayateLookupSources (rotationPlan switchingPlan)
open HayateMessageRead (both pair_eq)
open HayateLocations (Version)

open NativeBatch.Engine (Context)
open Joint.ByteOracle (Outer outer Hash enc)
open Joint.ByteOracle.Xof (receipt response)
open InputIndexedOracle (World)
open Joint.ByteOracle.Xof.Deferred (Request load messages)
open WhirTableSlots (Tables)
variable {L : ℕ} {off : ℕ} {cfg : NativeBatch.Manifest.Config}
    {source : Parser.Source k} {previous : Fin task.schedule.length →
      (Outer L → HayateProfiles.Tape) → Outer L → K}
    {body : task.P} {draw : Fin task.schedule.length → Outer L}
    {claim : Statement k} {xs : Stream}

open HayateParentBytes (Primary Secondary direct readMain readKey main_exact key_exact)
open HayateParentRoots (mainRoots keyRoots)
open HayatePublicClaim (recorded)
open HayateSetupBytes (Roots)
open HayateStatementWords (Key)
open Joint.Early (Preview)
open HayateJointOrder (Witness)
open WhirMultiProof (Descriptor)
variable {n t late : ℕ} {e : HayateDelayed.Plan} {u : Tables t} {v : Version}

namespace Headers
open HayatePublicClaim (normal)
open HayateParentBytes (name secondary)
variable {small : k ≤ 1024} {pk : HayateStatementWords.Key}
    {r : ℕ} {req : Request r} {pf : Vectors.Proof} {w : World}

variable (h : Session v k)

namespace Session
variable {rotate : Bool} {s : Spec (Vectors.index rotate) k goal} {fmt : Fields s}
    {p : Layout fmt} {request : Request s.r} {keys : List (Hash L)}
    {doc : s.P} {addr : Fin s.schedule.length → Outer L}
    {prior : Fin s.schedule.length → (Outer L → HayateProfiles.Tape) → Outer L → K}

open CircuitFlow (snapshot Ready Visit Logged)
open Joint.ByteOracle.Xof.Deferred (early slot)
open HayateRustTokens (Trace Token)
variable {x y : HayateFlow.Cursor} {ts : List Token} {calls : List Wire.Bytes}

open Joint.PublicRows (assign honest build trusted)
open Joint.ByteOracle.Xof.Submitted (hits)
open HayateLocations (count keyCount)

def labeling (v : Version) (rotate : Bool) (s : Spec (Vectors.index rotate) k goal) :=
  ∀ c : Statement k,
    if rotate then ∃ sz : s.r = count v k,
      s.pub c = assign sz (HayatePackedCertificates.blind v c)
    else ∃ sz : s.r = keyCount k,
      s.pub c = assign sz (HayatePackedCertificates.key v c)

def geometry (v : Version) (k : ℕ) (rotate : Bool) {r : ℕ} (req : Request r) :=
  if rotate then HayateGeometry.Rotation v k req.plan else HayateGeometry.Switching k req.plan

structure Authentic (a : Setup) (w : World) (keys : List (Hash L))
    (pk : HayateStatementWords.Key) (claim : Statement k) : Prop where
  statement : h.represents pk claim
  repeated : h.y.1 = h.x.1.2.2
  bank : honest a (Wire.Replay.Single.Xof.hash w) pk h.x
  recorded : hits L keys (build a (Wire.Replay.Single.Xof.hash w) pk h.x.1.2.1 h.x.1.2.2.1)

theorem public_rows
    (kind : labeling v rotate s) (geom : geometry v k rotate request)
    (setup : h.Authentic a w keys pk claim)
    (order : h.ordered rotate request pf)
    (d : (load request w a pf).Dimensions)
    (done : (load request w a pf).Resolved)
    (seen : hits L keys (Directory.queries (Vectors.tables (load request w a pf).original pf)
      d.valid request.fit (Wire.Replay.Single.Xof.hash w))) :
    trusted a (Vectors.index rotate) (Vectors.tables (load request w a pf).original pf)
      d.valid (Wire.Replay.Single.Xof.hash w) (enc L) (receipt w keys)
        (assign request.plan.size (s.pub (normal v claim))) := by
  obtain ⟨_,checked⟩ := done
  have known := Joint.ByteOracle.Xof.calls (w := w) setup.recorded
  have eq : (normal v claim).statement.key = pk := setup.statement.2.1
  have labels := kind (normal v claim)
  cases rotate
  · obtain ⟨sz,pub⟩ := labels
    have links := PublicRows.switch_labels (plan := request.plan) (y := h.y)
      (u := Vectors.tables (load request w a pf).original pf) geom rfl
      (request.plan.size.trans sz) order.1 setup.bank setup.repeated
    rw [pub,HayatePackedCertificates.key,eq]
    exact fun {_} record free => PublicRows.Bank.trusted _ checked (Joint.ByteOracle.Xof.calls seen)
      (fun _ mem => known _ (List.mem_append_right _ mem)) links record free
  obtain ⟨sz,pub⟩ := labels
  have links := PublicRows.blind_labels (plan := request.plan)
    (u := Vectors.tables (load request w a pf).original pf) geom rfl
    (request.plan.size.trans sz) order.1 setup.bank
  rw [pub,HayatePackedCertificates.blind,eq]
  exact fun {_} record free => PublicRows.Bank.trusted _ checked (Joint.ByteOracle.Xof.calls seen)
    (fun _ mem => known _ (List.mem_append_left _ mem)) links record free

end Session
end Headers

end Notice

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
