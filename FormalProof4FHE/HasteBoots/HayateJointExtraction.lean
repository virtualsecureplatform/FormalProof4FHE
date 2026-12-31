module
public import FormalProof4FHE.HasteBoots.HayateJointDecoded

@[expose] public section
/-! One cache, supported by the measured process at the same visible
output, suffices for every accepted typed opening with the logged queries
and visible request names. No honest-prover or sampling-success condition
is imposed on these proofs. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay HayateDesign PublicCoin NativeFields
open NativeRootMessage (Digest)
open HayateGoldSix (K)
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

namespace Verifier

open HayateSide (Memory Visible Space)
open HayateConsistency (Log seen agrees overhead)
open HayateLogTransfer (Transcript chance observed)
open HayateAverage (mean)
open Wire.Replay (searchCost charge)
open Quantum OracleSpec

variable {X V B : Type} {a : Setup} {q : ℕ}

variable (enc : X ↪ Bytes) (parse : Parse) (rest : SetupTail)

def extractsAll (a : Setup) (f : Coins) (names : Names) (l : Log X) (d : Memory X) :=
  ∃ free : d.CollisionFree, ∀ (api : Backend) (more : Coins) (pf : Opening a),
    pf.accepted enc parse rest names l api ⟨f,more⟩ →
    pf.found api ⟨f,more⟩ (frozen enc rest d free)

theorem uncharged {f : Coins} {names : Names} {log : Log X} {d : Memory X}
    (seen : seen log d) (ok : ¬ReplayJoint.failed enc parse rest a f names d) :
    extractsAll enc parse rest a f names log d := by
  obtain ⟨free,safe⟩ := not_forall.mp ok
  exact ⟨free,fun _ _ _ h => (h.or_charge seen free).resolve_right safe⟩

variable [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (p : Wire.Replay.Joint X B) (q : ℕ)

def supported (a : Setup) (out : Ledger X (Visible X B)) (f : Coins) (v : Visible X B) :=
  ∃ d : Memory X, seen (out.log f v) d ∧ d.size ≤ q ∧ (p.joint q).run f q (v,d) ≠ 0 ∧
    extractsAll enc parse rest a f (out.names v) (out.log f v) d

def missed (a : Setup) (out : Ledger X (Visible X B)) (f : Coins)
    (h : HayatePurification.Hash X) (v : Visible X B) :=
  agrees (out.log f v) h ∧ ¬supported enc parse rest p q a out f v

theorem missing_le (out : Ledger X (Visible X B)) :
    chance p q (missed enc parse rest p q a out) ≤
      chance p q (ReplayJoint.failure enc parse rest p q a out).actual := by
  refine HayateLogTransfer.mono p q fun f h v bad => ⟨?_,bad.1⟩
  rintro ⟨d,log,thin,nz,ok⟩
  exact bad.2 ⟨d,log,thin,nz,uncharged enc parse rest log ok⟩

theorem measured_output (out : Ledger X (Visible X B)) (hq : q ≤ 2 * (2^64+2^40))
    (hp : Dialogue.Protected 25 (ReplayJoint.Program a)) :
    observed p q (fun f z => seen (out.log f z.1) z.2 ∧
      ¬extractsAll enc parse rest a f (out.names z.1) (out.log f z.1) z.2) ≤
      searchCost q + 1 / (2:ℝ)^310 := by
  refine le_trans ?_ (ReplayJoint.measured enc parse rest p out.names hq hp)
  refine HayateAverage.mono fun f => HayateWave.mono ?_ _
  intro z hz
  exact Classical.byContradiction fun safe => hz.2 (uncharged enc parse rest hz.1 safe)

variable (p : Setup → Wire.Replay.Joint X B) (parsers : Setup → Parse)
    (tails : Setup → SetupTail) (out : Setup → Ledger X (Visible X B))

def risk :=
  mean (fun a => chance (p a) q (missed enc (parsers a) (tails a) (p a) q a (out a)))

theorem extraction (hq : q ≤ 2 * (2^64+2^40)) :
    risk enc q p parsers tails out ≤ 6 / (2:ℝ)^268 + Wire.Replay.charge q :=
  (HayateAverage.mono (fun a => missing_le enc (parsers a) (tails a) (p a) q (out a))).trans
    (ReplayJoint.cost enc q p parsers tails out hq)

theorem pq (hq : q ≤ 2^64+2^40) :
    risk enc q p parsers tails out ≤ 1 / (2:ℝ)^131 :=
  (extraction enc q p parsers tails out (by omega)).trans (Wire.Replay.ordinary hq)

theorem pq_double (hq : q ≤ 2 * (2^64+2^40)) :
    risk enc q p parsers tails out ≤ 1 / (2:ℝ)^129 :=
  (extraction enc q p parsers tails out hq).trans (Wire.Replay.double hq)

end Verifier

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
