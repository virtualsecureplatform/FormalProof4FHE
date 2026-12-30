module
public import FormalProof4FHE.HasteBoots.HayateSwitchAccepted

@[expose] public section
/-! Simultaneous extraction from one measured database. For true random
functions, a good explanation must be in the support of the same
computation at this very output. It contains at most one cell per
hash-query layer. -/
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

variable (enc : X ↪ Bytes) (rest : SetupTail)


def extractsAll (a : Setup) (f : Coins) (names : Names) (l : Log X) (d : Memory X) :=
  ∃ free : d.CollisionFree, ∀ (api : Backend) (more : Coins) (pf : Decoded a),
    accepted enc rest names l api ⟨f,more⟩ pf →
    pf.found api ⟨f,more⟩ (frozen enc rest d free)

theorem uncharged {f : Coins} {names : Names} {l : Log X} {d : Memory X}
    (log : seen l d) (ok : ¬failed enc rest a f names d) :
    extractsAll enc rest a f names l d := by
  unfold failed at ok
  push Not at ok
  obtain ⟨free,safe⟩ := ok
  exact ⟨free,fun _ _ _ h => (h.or_charge log free).resolve_right safe⟩

variable [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (p : Joint X B) (q : ℕ)

def supports (a : Setup) (out : Ledger X (Visible X B)) (f : Coins) (v : Visible X B) :=
  ∃ d : Memory X, seen (out.log f v) d ∧ d.size ≤ q ∧ (p.joint q).run f q (v,d) ≠ 0 ∧
    extractsAll enc rest a f (out.names v) (out.log f v) d

def failure (a : Setup) (out : Ledger X (Visible X B)) :
    Transcript Digest Response X (Visible X B) where
  log := out.log
  cap := out.cap
  check f v := ¬supports enc rest p q a out f v

theorem on_support (out : Ledger X (Visible X B)) {f : Coins} {z : Space X B}
    (h : (failure enc rest p q a out).simulated f z) (nz : (p.joint q).run f q z ≠ 0) :
    tracked enc rest a out.names f z := by
  by_contra ok
  have thin : z.2.size ≤ q := Nat.le_of_not_gt fun gt =>
    nz ((p.simulation f q q le_rfl).2 z gt)
  exact h.1 ⟨z.2,h.2,thin,nz,uncharged enc rest h.2 ok⟩

open HayateWave (cut Wave mass)

theorem support_le {U : Type} [Fintype U] {P Q : U → Prop} {w : Wave U}
    (h : ∀ z, P z → w z ≠ 0 → Q z) : mass (cut P w) ≤ mass (cut Q w) := by
  rw [HayateWave.weight,HayateWave.weight]
  refine sum_le_sum fun z _ => ?_
  by_cases nz : w z = 0
  · simp [nz]
  by_cases ok : P z
  · simp [ok,h z ok nz]
  simp [ok]
  split <;> positivity

theorem supported (out : Ledger X (Visible X B)) (hq : q ≤ 2 * (2^64+2^40))
    (hp : Dialogue.Protected 25 (Program a)) :
    chance p q (failure enc rest p q a out).actual ≤ charge q := by
  refine (HayateLogTransfer.transfer p q _).trans (add_le_add_left ?_ _)
  refine le_trans ?_ (measured enc rest p out.names hq hp)
  exact HayateAverage.mono fun _ => support_le fun _ h nz => on_support enc rest p q out h nz

def missed (a : Setup) (out : Ledger X (Visible X B)) (f : Coins) (z : Space X B) :=
  seen (out.log f z.1) z.2 ∧
    ¬extractsAll enc rest a f (out.names z.1) (out.log f z.1) z.2

theorem measured_output (out : Ledger X (Visible X B)) (hq : q ≤ 2 * (2^64+2^40))
    (hp : Dialogue.Protected 25 (Program a)) :
    HayateLogTransfer.observed p q (missed enc rest a out) ≤ searchCost q + 1 / (2:ℝ)^310 := by
  refine le_trans ?_ (measured enc rest p out.names hq hp)
  refine HayateAverage.mono fun f => HayateWave.mono ?_ _
  intro z hz
  exact Classical.byContradiction fun safe => hz.2 (uncharged enc rest hz.1 safe)

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
