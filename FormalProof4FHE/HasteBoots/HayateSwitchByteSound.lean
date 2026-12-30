module
public import FormalProof4FHE.HasteBoots.HayateSwitchByteBad

@[expose] public section
/-! No instrumented output in the experiment. A proof, message and
role are obtained from the measured result. Run the real verifier with its
single oracle, require the correct root and test for any incorrect target
or out-of-domain sample. -/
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

namespace Binding
open Honest

variable (rest : SetupTail) (extra : Extra) (submit : Output L R → Option (Case a))

def falseOpening (t : Table L) (z : Output L R) :=
  let I := reader L extra
  ∃ c s, submit z = some c ∧
    c.proof.verify (I.api t) (I.coins t) rest = .done s ∧
    c.rooted (I.hash t) ∧ ¬c.correct (I.api t) (I.coins t) rest

def checker (z : Output L R) : Reads (Address L) Response Receipt :=
  match submit z with
  | none => .done Access.blank
  | some c => archiveRun (reader L extra) rest c

theorem sound (p : Adversary L R) (ok : Good liveRoots a) (size : Size.Proper rest)
    (le : q + 4217913 ≤ 2^64+2^40) :
    probability p q (falseOpening rest extra submit) ≤ charge (2*(q+4217913)) := by
  let init := checker rest extra submit
  let base : Address L := .inl 0
  obtain ⟨V,fin,dec,u,output,same⟩ :=
    HayateWide.Reversible.realizes p q init base 4217913
  let view := fun z => HayateWide.Reversible.report Access.blank (output z)
  refine le_trans ?_ (audited rest extra u view ok le)
  refine HayateAverage.mono fun t => ?_
  refine HayateWide.Reversible.accepted p q init base same Access.blank
    t (falseOpening rest extra submit t) (bad rest extra a t) ?_
  rintro z ⟨c,s,selected,pass,rooted,err⟩
  have dom := full_range (c := c) L size pass
  obtain ⟨log,price⟩ := collected (reader L extra) (c := c) pass rooted dom
  simp only [init,checker,selected]
  exact ⟨price,c,log,err⟩


end Binding

end Single


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
