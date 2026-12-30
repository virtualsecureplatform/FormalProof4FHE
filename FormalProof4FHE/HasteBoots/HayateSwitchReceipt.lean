module
public import FormalProof4FHE.HasteBoots.HayateSwitchApplications
public import FormalProof4FHE.HasteBoots.HayateSwitchBudget

@[expose] public section
/-! Build the ledger from the verifier's returned cursor and recorded answers.
Only the fixed finite oracle domain is a parameter. The log-size bound
follows from the verifier, and the padding never hides a used address. -/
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


variable (enc : X ↪ Bytes)

def Cursor.inRange (s : Cursor) := ∀ k ∈ s.queries, ∃ x, enc x = k

def Cursor.entries (s : Cursor) (H : Hash) : Log X :=
  s.queries.filterMap fun k =>
    if h : ∃ x, enc x = k then some ⟨h.choose,H k⟩ else none

theorem cursor_covers {s : Cursor} (H : Hash) (h : s.inRange enc) :
    Covers enc (s.entries enc H) H s := by
  intro k hk
  have existsKey := h k hk
  refine ⟨existsKey.choose,existsKey.choose_spec,List.mem_filterMap.mpr ⟨k,hk,?_⟩⟩
  rw [dite_eq_left existsKey]

variable [DecidableEq X]

theorem entries_cap (s : Cursor) (H : Hash) :
    (loggedCells (s.entries enc H)).card ≤ s.queries.length := by
  unfold loggedCells
  exact (List.toFinset_card_le _).trans (by rw [List.length_map]; exact List.length_filterMap_le _ _)

structure Receipt where
  cursor : Cursor
  hash : Hash

/-- Arbitrary malformed outputs still give a bounded experiment. A
completed verifier cannot reach the oversized branch. -/
def book (output : V → Receipt) : Ledger X V where
  names v := (output v).cursor.names
  log _ v :=
    let r := output v
    if r.cursor.queries.length ≤ 11794 then r.cursor.entries enc r.hash else []
  cap _ v := by
    dsimp only
    split
    · rename_i small
      exact (entries_cap enc _ _).trans (small.trans (by decide +kernel))
    · simp [loggedCells]

theorem issued {pf : Decoded a} {api : Backend} {rest : SetupTail} {f : Feed}
    {output : V → Receipt} {v : V} (success : pf.verify api f rest = .done (output v).cursor)
    (domain : (output v).cursor.inRange enc)
    (answers : ∀ k ∈ (output v).cursor.queries, (output v).hash k = api.hash k) :
    accepted enc rest ((book enc output).names v) ((book enc output).log f.first v) api f pf := by
  have small := (verify_cost success).1
  refine ⟨_,success,rfl,?_⟩
  simp only [book,ite_eq_left small]
  intro k hk
  rw [← answers k hk]
  exact cursor_covers enc (output v).hash domain _ hk

theorem addresses {pf : Decoded a} {api : Backend} {rest : SetupTail} {f : Feed} {s : Cursor}
    (success : pf.verify api f rest = .done s) (j : ℕ) (hj : j < s.draws.length) :
    ∃ hj' : j < 25, s.names ⟨j,hj'⟩ = s.draws[j] := by
  have bound := (verify_cost success).2.1
  exact ⟨by omega,by simp [Cursor.names,hj]⟩

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
