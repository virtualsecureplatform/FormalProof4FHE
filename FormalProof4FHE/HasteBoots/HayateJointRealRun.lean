module
public import FormalProof4FHE.HasteBoots.HayateJointXofBound
public import FormalProof4FHE.HasteBoots.HayateJointDirectoryRun

@[expose] public section
/-! A run on the input-indexed random stream. The verifier
uses the ordinary hash and unbounded field sampler, with the same
directory and the same recorded submission for each role. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open NativeFields HayateDesign
open NativeRootMessage (Digest)
open Wire (Bytes)
open Wire.Replay
open PublicCoin (Response)
open InputIndexedOracle (World Byte law shake)
open HayateAverage (mean)
open HayateWave (mass cut)
open MeasureTheory
open Circuit.Replay
open HayateWide.Reversible (run probability)
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

namespace ByteOracle.Xof
variable {L n q k dense : ℕ} {m : Rotation k} {s : Key k}
    {R : Type} [Fintype R] [DecidableEq R]

open Circuit.Replay (PacketAt)
open WhirTableSlots (Tables)
open HayateConsistency (Log agrees)
open HayatePayload (Stream)
variable {a : Setup} {i : Fin 6} {goal : Circuit.Statement k → Prop} {role : Spec i k goal}

abbrev TraceLog (L : ℕ) := Log (Hash L)

def response (L : ℕ) (w : World) (x : Outer L) : HayateProfiles.Tape :=
  InputIndexedOracle.block w (outer L x) 0 (576*8)

def receipt (w : World) (keys : List (Hash L)) : TraceLog L :=
  keys.map fun x => ⟨x,Single.Xof.hash w (enc L x)⟩

theorem consistent (w : World) (keys : List (Hash L)) :
    agrees (receipt w keys) (Reversible.hashes (table L w)) := by
  apply (HayateConsistency.actual _ _).mpr
  intro p hp
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
  exact digests w x

theorem calls {w : World} {keys : List (Hash L)} {xs : List Bytes}
    (sub : ∀ x ∈ xs, ∃ k ∈ keys, enc L k = x) :
    logged (enc L) (receipt w keys) (Single.Xof.hash w) xs := by
  intro x hx
  obtain ⟨k,h,rfl⟩ := sub x hx
  exact ⟨k,rfl,List.mem_map.mpr ⟨k,h,rfl⟩⟩

theorem raw (L : ℕ) (w : World) :
    response L w = Experiment.outer (Reversible.draws (table L w)) :=
  funext fun x => (circuit w x).symm

theorem feed (L : ℕ) (w : World) :
    Single.Xof.feed w = ⟨Experiment.pcs (Reversible.draws (table L w)),
      Single.continuation (Single.Xof.extra w) (Experiment.pcs (Reversible.draws (table L w)))⟩ := by
  rw [Single.Xof.feed_eq w L]
  rfl

def accepted (scanner : role.Scanner a (Outer L))
    (ns : Output L R → Fin role.schedule.length → Outer L) (w : World) (z : Output L R)
    (dense : ℕ) (names : Names) (keys : List (Hash L)) (c : Circuit.Statement k) (page : Stream) :=
  ∃ (pf : PacketAt a i) (p : role.Paper) (endState : Cursor)
    (t cap : ℕ) (u : Tables t),
    Spec.Scanner.Registered a (Single.Xof.hash w) (enc L) (receipt w keys) c dense p pf u cap ∧
    pf.raw.verify (backend (Single.Xof.hash w)) (Single.Xof.feed w)
      (Parameters.tail a) = .done endState ∧
    names = endState.names ∧ (∀ x ∈ endState.queries, ∃ k ∈ keys, enc L k = x) ∧
    p.checked a (List.ofFn (response L w ∘ ns z)) c page ∧
    scanner.observed ns (response L w) z (enc L) (receipt w keys) u p

omit [Fintype R] [DecidableEq R] in
theorem checked {scanner : role.Scanner a (Outer L)}
    {ns : Output L R → Fin role.schedule.length → Outer L} {w : World} {z : Output L R}
    {names : Names} {keys : List (Hash L)} {c : Circuit.Statement k} {page : Stream}
    (h : accepted scanner ns w z dense names keys c page) :
    scanner.checked (Parameters.tail a) ns (enc L) (Reversible.draws (table L w)) z
      dense names (receipt w keys) c page := by
  obtain ⟨pf,p,e,_,_,_,reg,run,names,domain,checks,seen⟩ := h
  rw [raw L w] at checks seen
  rw [feed L w] at run
  exact ⟨pf,backend (Single.Xof.hash w),_,e,p,(PacketAt.issued reg.sent).1,reg.target,run,names,
    calls domain,reg.registration,checks,reg.traced seen⟩

end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
