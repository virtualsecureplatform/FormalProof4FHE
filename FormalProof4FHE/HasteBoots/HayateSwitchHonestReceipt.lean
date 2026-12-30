module
public import FormalProof4FHE.HasteBoots.HayateSwitchTrueHash
public import FormalProof4FHE.HasteBoots.HayateSwitchHonestCase

@[expose] public section
/-! Archive both the verifier and the honest builder. Parallel calls
may be permuted. The program needs to preserve only the digest answers at
these addresses and the verifier's challenge names. -/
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
set_option maxHeartbeats 600000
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
open HayateGoldSix NativeFields Plan

namespace Honest

variable {f : Feed} {rest : SetupTail} {s : Cursor} {c : Case a}
    {api : Backend} {d : Memory X} {l : Log X}

theorem full_cost (pass : c.proof.verify api f rest = .done s) :
    (s.queries ++ c.calls api.hash).length ≤ 2108945 := by
  have h := (verify_cost pass).1
  have t := c.bound api.hash
  rw [List.length_append]; omega

variable (enc : X ↪ Bytes) [DecidableEq X]

def archive (output : V → Receipt) : Ledger X V where
  names v := (output v).cursor.names
  log _ v :=
    let r := output v
    if r.cursor.queries.length ≤ 2108945 then r.cursor.entries enc r.hash else []
  cap _ v := by
    dsimp only
    split
    · rename_i small
      exact (entries_cap enc _ _).trans (small.trans (by decide +kernel))
    · simp [loggedCells]

/-- Full successful execution with its genuine responses. The complete
tree and the opening can be captured in any interleaving. -/
def executed (rest : SetupTail) (r : Receipt) (api : Backend) (f : Feed) (c : Case a) :=
  ∃ s, c.proof.verify api f rest = .done s ∧ c.rooted api.hash ∧
    s.draws = r.cursor.draws ∧ (s.queries ++ c.calls api.hash).Perm r.cursor.queries ∧
    r.cursor.inRange enc ∧ EqualOn api.hash r.hash r.cursor.queries

variable {enc : X ↪ Bytes} {v : V} {output : V → Receipt}

omit [DecidableEq X] in
theorem tree_stored (log : seen l d) (free : d.CollisionFree)
    (tree : ∀ k ∈ c.calls api.hash, ∃ x, enc x = k ∧ ⟨x,api.hash k⟩ ∈ l) :
    Stored (frozen enc rest d free) api.hash (c.calls api.hash) := by
  intro k hk
  obtain ⟨x,rfl,mem⟩ := tree k hk
  exact (HayateDatabase.atKey enc d x).trans (log _ mem)

theorem archive_ok {h : HayatePurification.Hash X}
    (pass : executed enc rest (output v) (backend (ideal enc h)) f c) :
    agrees ((archive enc output).log f.first v) h := by
  obtain ⟨s,done,_,_,order,dom,same⟩ := pass
  have small := order.length_eq.ge.trans (full_cost (c := c) done)
  simp only [archive,ite_eq_left small]
  exact (receipt_iff dom).mpr same

theorem observed_ok (pass : executed enc rest (output v) api f c)
    (ok : Good liveRoots a) (log : seen ((archive enc output).log f.first v) d)
    (all : extractsAll enc rest a f.first ((archive enc output).names v)
      ((archive enc output).log f.first v) d) : c.correct api f rest := by
  obtain ⟨s,done,rooted,draw,order,dom,same⟩ := pass
  have small := order.length_eq.ge.trans (full_cost (c := c) done)
  have cover : Covers enc ((archive enc output).log f.first v) api.hash (output v).cursor := by
    intro k hk
    simp only [archive,ite_eq_left small]
    rw [← same k hk]
    exact cursor_covers enc (output v).hash dom k hk
  obtain ⟨free,ex⟩ := all
  have names : (archive enc output).names v = s.names := by
    change (output v).cursor.names = s.names
    funext i
    simp only [Cursor.names,draw]
  have run := ex api f.more c.proof ⟨s,done,names,fun k hk =>
    cover k (order.mem_iff.mp (List.mem_append_left _ hk))⟩
  exact Case.valid (c := c) (api := api) (b := frozen enc rest d free) (H := api.hash) ok
    (tree_stored (rest := rest) (api := api)
    (enc := enc) (c := c) log free (fun k hk =>
      cover k (order.mem_iff.mp (List.mem_append_right _ hk)))) rooted run


end Honest

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
