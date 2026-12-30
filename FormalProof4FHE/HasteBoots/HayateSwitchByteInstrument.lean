module
public import FormalProof4FHE.HasteBoots.HayateSwitchByteTicket

@[expose] public section
/-! Build one instrumented circuit for all tests of the submitted
output. Its acceptance marginal is exact on each fixed oracle, including
programs whose initial state is subnormalized. -/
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

variable (rest : SetupTail) (extra : Extra) (submit : Output L R → Option (Decoded a))

variable (p : Adversary L R) (q : ℕ)

structure Instrument (L : ℕ) (R : Type) where
  V : Type
  [fin : Fintype V]
  [dec : DecidableEq V]
  circuit : Adversary L V
  output : Output L V → Ticket L R

attribute [instance] Instrument.fin Instrument.dec

def Same (u : Instrument L R) :=
  ∀ t : Table L, ∀ e : Ticket L R → Prop,
    mass (cut (fun z => e (u.output z)) (HayateWide.Reversible.run u.circuit t (q+23611))) =
      mass (cut (fun z => e (finish rest extra submit t z)) (HayateWide.Reversible.run p t q))

theorem exists_same : ∃ u, Same rest extra submit p q u := by
  obtain ⟨V,fin,dec,u,output,same⟩ :=
    HayateWide.Reversible.realizes p q (issue rest extra submit) (.inl 0) 23611
  refine ⟨⟨V,u,fun z => HayateWide.Reversible.report none (output z)⟩,?_⟩
  intro t e
  exact same _ (fun w => e (HayateWide.Reversible.report none w))

def instrument := (exists_same rest extra submit p q).choose

theorem identical : Same rest extra submit p q (instrument rest extra submit p q) :=
  (exists_same rest extra submit p q).choose_spec

def acceptedAt (check : Output L R → Prop) :=
  probability p q (fun t z => success rest extra submit t z ∧ check z)

theorem acceptance (check : Output L R → Prop) :
    let u := instrument rest extra submit p q
    probability u.circuit (q+23611) (fun _ z => shown check (u.output z)) =
      acceptedAt rest extra submit p q check := by
  refine congrArg mean (funext fun t => ?_)
  rw [identical rest extra submit p q t (shown check)]
  simp only [faithful]


end Extraction

end Single


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
