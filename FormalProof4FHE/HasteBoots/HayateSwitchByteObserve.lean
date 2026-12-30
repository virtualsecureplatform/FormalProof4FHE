module
public import FormalProof4FHE.HasteBoots.HayateSwitchByteOpened

@[expose] public section
/-! Average over the extra response bytes, run the actual compiled
circuit with a compressed hash oracle and measure the output together
with its terminal database. The measured acceptance law is exact. -/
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

local instance registerEq (L : ℕ) (V : Type) [DecidableEq V] :
    DecidableEq (HayateWide.Registers Digest (Other L) Response V) :=
  Binding.publicEq Digest (Other L) Response V


variable (u : Instrument L R) (q : ℕ)

abbrev Registers (L : ℕ) (V : Type) :=
  HayateWide.Registers Digest (Other L) Response V

def machine (suffix : Other L → Suffix) :=
  HayateWide.simulate (HayateWide.Reversible.simulate u.circuit) divide suffix

def ticket (v : Visible (Other L) (Registers L u.V)) : Ticket L R :=
  u.output (HayateWide.Reversible.keep v.2)

def observe (event : Coins → Ticket L R → Memory (Other L) → Prop) :=
  mean fun y => HayateLogTransfer.observed (machine u y) (2*q)
    (fun f z => event f (ticket u z.1) z.2)

theorem marginal (check : Ticket L R → Prop) :
    observe u q (fun _ v _ => check v) =
      probability u.circuit q (fun _ z => check (u.output z)) := by
  rw [HayateWide.Reversible.measure,HayateWide.measured _ divide]
  refine congrArg mean (funext fun y => ?_)
  exact visible (machine u y) (2*q) (fun _ v => check (ticket u v))

theorem observed_le {e g : Coins → Ticket L R → Memory (Other L) → Prop}
    (h : ∀ f v d, e f v d → g f v d) :
    observe u q e ≤ observe u q g :=
  HayateAverage.mono fun _ => HayateAverage.mono fun _ =>
    HayateWave.mono (fun _ => h _ _ _) _

variable [Fintype R] [DecidableEq R] (rest : SetupTail) (extra : Extra) (submit : Output L R → Option (Decoded a))
    (p : Adversary L R) (check : Output L R → Prop)

def extractAt :=
  observe (instrument rest extra submit p q) (q+23611) (recovered rest extra submit check)

theorem extracts_le :
    extractAt q rest extra submit p check ≤ acceptedAt rest extra submit p q check := by
  rw [← acceptance rest extra submit p q check]
  let sim := instrument rest extra submit p q
  refine le_trans ?_ (marginal sim (q+23611) (shown check)).le
  exact observed_le _ _ (fun _ _ _ h => displayed rest extra submit check h)


end Extraction

end Single


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
