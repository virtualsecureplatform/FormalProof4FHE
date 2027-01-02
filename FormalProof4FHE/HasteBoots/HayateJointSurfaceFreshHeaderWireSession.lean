module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderWireStacks

@[expose] public section
/-! Compose the five Rust tuple encoders with the paired session constructed from verified sizes. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Request)
open HayateSetupBytes (Roots Switching)
open NativePrefixCodec (Codec)
open NativeRootMessage (Digest)
open HayatePayload (ordinal)
open WhirMultiProof (Raw)
open HayateLocations (Version)
open HayateStatementWords (Cipher Gate Acc Mask Lut)
open Wire (Bytes)
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 56000
namespace MachineCode.Blocks.Fresh
variable {α : Type} {n k : Nat} {v : Version} {cell : Datum} {cells : List Datum}
    {xs : List α} {mem : Heap} {out : Bytes}
open HayateParentBytes (direct Primary Secondary gates starts carries
  initialCount carryCount gateCount)
open HayateStatementWords (mask table accumulator gate)
open NativeByteCodec renaming digest → headerDigest
open WhirProofBytes (word)
variable {small : k ≤ 1024} {read : HeaderField} {put : α → Datum} {c : Codec α}
open Caller.Manifest (Arrays grid session vector vector_exact Rectangle Sized dimension)
open Notice.Headers (Session)
open HayateSetupBytes (mainContexts keyContexts)
open HayateRustEntry (Entry)
open HayateRustSchedule (branch)
variable {ss : List (List Digest)} {q : Arrays} {pub : HayateSetupBytes.Setup}
    {lh rh : Digest} {gs : Fin k → Gate v} {acc : Fin k → Acc} {b : Bool}

def sessionBytes (small : k ≤ 1024) (h : Session v k) (b : Bool) : Bytes :=
  if b then (HayateParentBytes.rotation v k small).encode h.x
  else (HayateParentBytes.key v k small).encode h.y

theorem wire_session {kind : Entry} {gs : Fin k → Gate (HayateRustSchedule.branch kind)}
    (fit : Sized q (HayateRustSchedule.branch kind) k) (small : k ≤ 1024)
    (one : kind = .direct16 → k = 1) (many : kind = .batch → 1 < k) :
    let site := headerSite b kind
    wireFields site ((collectedHeader q pub lh rh gs acc).fields site) =
      some (sessionBytes small (Manifest.session q pub lh rh gs acc) b) := by
  dsimp only
  cases kind with
  | direct16 =>
    obtain rfl := one rfl
    cases b
    · rw [headerSite,wireFields]
      exact (congrArg wireSingle (data_single (pub := pub) (lh := lh) (rh := rh)
        (gs := gs) (acc := acc) fit)).trans (wire_single _ small)
    rw [headerSite,wireFields]
    exact (congrArg wireDirect (data_direct (pub := pub) (lh := lh) (rh := rh)
      (gs := gs) (acc := acc) fit)).trans (wire_direct _ small)
  | batch =>
    have nd : ¬ direct .fused k := fun h => Nat.ne_of_gt (many rfl) h.2
    cases b
    · rw [headerSite,wireFields]
      exact (congrArg wireBatched (data_batched (pub := pub) (lh := lh) (rh := rh)
        (gs := gs) (acc := acc) fit nd)).trans (wire_batched _ small nd)
      exact nofun
    rw [headerSite,wireFields]
    exact (congrArg wireFused (data_fused (pub := pub) (lh := lh) (rh := rh)
      (gs := gs) (acc := acc) fit nd)).trans (wire_fused _ small nd)
  | general17 =>
    have nd : ¬ direct .prefixed k := fun h => by cases h.1
    cases b
    · rw [headerSite,wireFields]
      exact (congrArg wireBatched (data_batched (pub := pub) (lh := lh) (rh := rh)
        (gs := gs) (acc := acc) fit nd)).trans (wire_batched _ small nd)
      exact nofun
    rw [headerSite,wireFields]
    exact (congrArg wirePrefixed (data_prefixed (pub := pub) (lh := lh) (rh := rh)
      (gs := gs) (acc := acc) fit)).trans (wire_prefixed _ small)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
