module
public import FormalProof4FHE.HasteBoots.HayateSwitchTrueHash

@[expose] public section
/-! Receipt-checked execution with the real random hash function. The
visible output supplies a cursor and alleged hash answers. The verifier
itself is run with the oracle. The checked log is derived from the
cursor and all reachable calls fit its bound. -/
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

open HayateSide (Memory Visible Space)
open HayateConsistency (Log seen agrees overhead)
open HayateLogTransfer (Transcript chance observed)
open HayateProbeFinding (Rule)
open HayateDatabase (cache)
open HayateAverage (mean)
open Quantum OracleSpec

variable {X V B : Type} {a : Setup} {q : ℕ}


theorem EqualOn.symm {H G : Hash} {xs : List Bytes} (h : EqualOn H G xs) : EqualOn G H xs :=
  fun k hk => (h k hk).symm

/-- A decoded submission may include completions from beyond the
challenge prefixes. These can be arbitrary. -/
structure Instance (a : Setup) where
  more : Coins
  proof : Decoded a

variable [DecidableEq X] (enc : X ↪ Bytes) (rest : SetupTail)
    (output : Visible X B → Receipt) (choose : Coins → Visible X B → Instance a)

def realRun (f : Coins) (h : HayatePurification.Hash X) (v : Visible X B) :=
  let r := output v
  let u := choose f v
  u.proof.verify (backend (ideal enc h)) ⟨f,u.more⟩ rest = .done r.cursor ∧
    r.cursor.inRange enc ∧ EqualOn (ideal enc h) r.hash r.cursor.queries

def recordedRun (f : Coins) (v : Visible X B) :=
  let r := output v
  let u := choose f v
  u.proof.verify (backend r.hash) ⟨f,u.more⟩ rest = .done r.cursor ∧ r.cursor.inRange enc

theorem from_receipt :
    realRun enc rest output choose =
      (selected (book enc output) (recordedRun enc rest output choose)).actual := by
  funext f h v
  apply propext
  constructor
  · rintro ⟨done,range,correct⟩
    refine ⟨⟨Decoded.rerun (alt := backend (output v).hash) done correct,range⟩,?_⟩
    have small := (verify_cost done).1
    change agrees ((book enc output).log f v) h
    simp only [book,ite_eq_left small]
    exact (receipt_iff range).mpr correct
  · rintro ⟨⟨done,range⟩,log⟩
    have small := (verify_cost done).1
    change agrees ((book enc output).log f v) h at log
    simp only [book,ite_eq_left small] at log
    have correct := (receipt_iff range).mp log
    exact ⟨Decoded.rerun (alt := backend (ideal enc h)) done correct.symm,range,correct⟩

def recoverRun (f : Coins) (z : Space X B) :=
  let r := output z.1
  let u := choose f z.1
  recordedRun enc rest output choose f z.1 ∧
    seen (r.cursor.entries enc r.hash) z.2 ∧
    ∃ free : z.2.CollisionFree, u.proof.found (backend r.hash) ⟨f,u.more⟩ (frozen enc rest z.2 free)

theorem from_measurement {f : Coins} {z : Space X B}
    (h : recoveredAt enc rest (book enc output) a (recordedRun enc rest output choose) f z) :
    recoverRun enc rest output choose f z := by
  obtain ⟨⟨pass,log⟩,free,ex⟩ := h
  obtain ⟨done,range⟩ := pass
  have small := (verify_cost done).1
  refine ⟨⟨done,range⟩,?_,free,ex _ _ _ ?_⟩
  · change seen ((book enc output).log f z.1) z.2 at log
    simpa only [book,ite_eq_left small] using log
  exact issued enc (output := output) (v := z.1) done range (fun _ _ => rfl)

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
