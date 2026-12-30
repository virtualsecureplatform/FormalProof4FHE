module
public import FormalProof4FHE.HasteBoots.HayateSwitchReadPacket

@[expose] public section
/-! A second pass over the successful cursor reads the digest
answers into a partial transcript. These are real queries to the same
oracle, charged in the simulation. No answer or log is supplied by the prover. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace Wire
open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest payload)
open NativeTranscript (utf8)
open TranscriptFrame (littleEndian sized)
open WhirMultiProof (Raw Cache raw raw_inj raw_len array array_len array_inj)

open PublicCoin

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

open WhirMultiProof (Adds Collision Safe)
open WhirCacheAgreement (Extends)
open HayateDatabase (Probe)
open HayateFollow (Decoder)

variable {m n : ℕ} {old final : Cache}
open HayateDesign

namespace Replay

open HayateGoldSix NativeFields Plan

variable {b : Registry} {H : Hash} {names : Names} {f : Feed} {style : Metadata}
    {s : Cursor} {d : ℕ} {p q : Plan K}

open HayateWide (Reads)

variable {A Y : Type}

namespace Access
variable (I : Access A Y)

variable {a : Setup} {w : A → Y} {pf : Decoded a} {rest : SetupTail}

def blank : Receipt := ⟨⟨0,[],[]⟩,fun _ => 0⟩

def collect : List Bytes → List Digest → Hash
  | k::ks,h::hs => fun x => if x = k then h else collect ks hs x
  | _,_ => fun _ => 0

theorem collected (H : Hash) (ks : List Bytes) :
    EqualOn H (collect ks (ks.map H)) ks := by
  induction ks with
  | nil => simp [EqualOn]
  | cons k ks ih =>
    intro x hx
    simp only [List.map_cons,collect]
    split
    · subst x; rfl
    · exact ih x ((List.mem_cons.mp hx).resolve_left (by assumption))

def capture (s : Cursor) : Reads A Y Receipt :=
  (I.many s.queries).bind fun hs => .done ⟨s,collect s.queries hs⟩

theorem capture_ok (s : Cursor) (w : A → Y) :
    ((I.capture s).result w).cursor = s ∧
    EqualOn (I.hash w) ((I.capture s).result w).hash s.queries ∧
    (I.capture s).cost w ≤ s.queries.length := by
  simp only [capture,Reads.result_bind,Reads.cost_bind,digests,Reads.result,Reads.cost,Nat.add_zero]
  exact ⟨trivial,collected _ _,I.many_cost _ _⟩

def record (rest : SetupTail) (pf : Decoded a) : Reads A Y Receipt :=
  (I.verifier rest pf).bind fun out =>
    match out with
    | .done s => I.capture s
    | _ => .done blank

theorem record_ok (done : pf.verify (I.api w) (I.coins w) rest = .done s) :
    let r := (I.record rest pf).result w
    r.cursor = s ∧ EqualOn (I.hash w) r.hash s.queries ∧
      (I.record rest pf).cost w ≤ 23611 := by
  have h := I.accepted_cost done
  obtain ⟨eq,same,cost⟩ := I.capture_ok s w
  have bound := (verify_cost done).1
  simp only [record,Reads.result_bind,Reads.cost_bind,verify,done]
  exact ⟨eq,same,by omega⟩


end Access


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
