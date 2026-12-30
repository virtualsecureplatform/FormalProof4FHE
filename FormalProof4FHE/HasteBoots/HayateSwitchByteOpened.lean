module
public import FormalProof4FHE.HasteBoots.HayateSwitchByteInstrument

@[expose] public section
/-! For a selected accepted submission, open the receipt using
only its visible hash answers and the challenge coins. A measured recovery
also requires all logged entries in the same terminal database and a unique
message with the correct samples and targets. -/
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
open HayateClean (Work)
open HayateWide (Reads)
open HayateWire (contents)

namespace Single

open HayateWide.Reversible (Circuit probability Realized)
variable {L : ℕ} {R : Type}

namespace Extraction
open HayateWave (Wave cut mass)

variable (rest : SetupTail) (extra : Extra) (submit : Output L R → Option (Decoded a))

variable (check : Output L R → Prop)

def receipt : Ticket L R → Receipt
  | none => Access.blank
  | some (_,r) => r

def verified (f : Coins) (v : Ticket L R) :=
  ∃ z r pf, v = some (z,r) ∧ check z ∧ submit z = some pf ∧
    pf.verify (backend r.hash) ⟨f,continuation extra f⟩ rest = .done r.cursor ∧
    r.cursor.inRange (enc L)

def actual (t : Table L) (v : Ticket L R) :=
  verified rest extra submit check (draws t) v ∧
    agrees ((book (enc L) receipt).log (draws t) v) (hashes t)

def recovered (f : Coins) (v : Ticket L R) (d : Memory (Other L)) :=
  ∃ z r pf, v = some (z,r) ∧ check z ∧ submit z = some pf ∧
    pf.verify (backend r.hash) ⟨f,continuation extra f⟩ rest = .done r.cursor ∧
    r.cursor.inRange (enc L) ∧ seen (r.cursor.entries (enc L) r.hash) d ∧
    ∃ free : d.CollisionFree,
      pf.found (backend r.hash) ⟨f,continuation extra f⟩ (frozen (enc L) rest d free)

theorem displayed {f : Coins} {v : Ticket L R} {d : Memory (Other L)}
    (h : recovered rest extra submit check f v d) : shown check v := by
  obtain ⟨z,r,pf,eq,sel,_⟩ := h
  exact ⟨z,r,eq,sel⟩

theorem correct {t : Table L} {z : Output L R}
    (size : Size.Proper rest) (selected : success rest extra submit t z ∧ check z) :
    actual rest extra submit check t (finish rest extra submit t z) := by
  obtain ⟨⟨pf,s,sent,pass⟩,sel⟩ := selected
  obtain ⟨r,eq,cursor,same⟩ := issued rest extra submit sent pass
  have sizeLog := (verify_cost pass).1
  have dom := covered L size pass
  have rerun := Decoded.rerun (api := (reader L extra).api t) (alt := backend r.hash)
    (f := (reader L extra).coins t) pass same
  rw [eq]
  constructor
  · exact ⟨z,r,pf,rfl,sel,sent,cursor.symm ▸ rerun,cursor.symm ▸ dom⟩
  simp only [book,receipt,cursor,ite_eq_left sizeLog]
  rw [reader_hash] at same
  exact (receipt_iff dom).mpr same

theorem measured {f : Coins} {v : Ticket L R} {d : Memory (Other L)}
    (pass : verified rest extra submit check f v)
    (log : seen ((book (enc L) receipt).log f v) d)
    (extract : extractsAll (enc L) rest a f ((book (enc L) receipt).names v)
      ((book (enc L) receipt).log f v) d) : recovered rest extra submit check f v d := by
  obtain ⟨z,r,pf,rfl,sel,sent,done,dom⟩ := pass
  have size : (receipt (some (z,r))).cursor.queries.length ≤ 11794 := (verify_cost done).1
  simp only [book,ite_eq_left size] at log extract
  obtain ⟨free,all⟩ := extract
  refine ⟨z,r,pf,rfl,sel,sent,done,dom,log,free,?_⟩
  exact all (backend r.hash) _ pf ⟨r.cursor,done,rfl,cursor_covers (enc L) r.hash dom⟩


end Extraction

end Single


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
