module
public import FormalProof4FHE.HasteBoots.HayateSwitchByteObserve

@[expose] public section
/-! Apply the measured extraction bound to the selected, fully
verified outputs of the instrumented reversible circuit. The same circuit
and database work for every test of the measured output. -/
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
variable {L : ℕ} {R : Type} [Fintype R] [DecidableEq R]

namespace Extraction
open HayateWave (Wave cut mass)

attribute [local instance] registerEq


variable (rest : SetupTail) (extra : Extra) (submit : Output L R → Option (Decoded a))
    (check : Output L R → Prop) (u : Instrument L R)

def ledger (u : Instrument L R) :=
  book (enc L) (receipt ∘ ticket u)

def gate (f : Coins) (v : Visible (Other L) (Registers L u.V)) :=
  verified rest extra submit check f (ticket u v)

omit [Fintype R] [DecidableEq R] in
theorem as_test (y : Other L → Suffix) :
    HayateWide.lift divide y
      (fun t v => actual rest extra submit check t (u.output (HayateWide.Reversible.keep v))) =
    (selected (ledger u) (gate rest extra submit check u)).actual := by
  funext f h v
  have eq : hashes (HayateWide.table divide f h y) = h := by
    funext x
    change (divide (divide.symm (h x,y x))).1 = _
    rw [divide.apply_symm_apply]
  rw [HayateWide.lift,actual,eq]
  rfl

omit [Fintype R] [DecidableEq R] in
theorem at_output {f : Coins} {z : Space (Other L) (Registers L u.V)}
    (ok : recoveredAt (enc L) rest (ledger u) a (gate rest extra submit check u) f z) :
    recovered rest extra submit check f (ticket u z.1) z.2 :=
  measured rest extra submit check ok.1.1 ok.1.2 ok.2

omit [Fintype R] [DecidableEq R] in
theorem transfer (ok : Good liveRoots a) (hq : q ≤ 2^64+2^40) :
    probability u.circuit q (fun t z => actual rest extra submit check t (u.output z)) ≤
      observe u q (recovered rest extra submit check) + charge (2*q) := by
  rw [HayateWide.Reversible.measure,HayateWide.measured _ divide,observe]
  conv_rhs => rhs; rw [← HayateAverage.const (Y := Other L → Suffix) (charge (2*q))]
  rw [← HayateAverage.add]
  refine HayateAverage.mono fun y => ?_
  rw [as_test]
  have cost := extract_cost (a := a) (q := 2*q) (enc L) rest (machine u y)
    (ledger u) (gate rest extra submit check u) (by omega) (joint_protected (guarantee ok))
  refine (sub_le_iff_le_add'.mp cost).trans (add_le_add_left ?_ _)
  refine HayateAverage.mono fun f => HayateWave.mono ?_ _
  exact fun z h => at_output rest extra submit check u h


end Extraction

end Single


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
