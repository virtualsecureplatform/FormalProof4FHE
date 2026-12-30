module
public import FormalProof4FHE.HasteBoots.HayateSwitchProbe
public import FormalProof4FHE.HasteBoots.HayateExceptions

@[expose] public section
/-! Joint digest and challenge experiment. The terminal output can depend
on arbitrary interleaved quantum queries. Only the request names have to
be in the visible output. The verifier's hash log can also depend on the
challenge table. -/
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
abbrev Names := Fin 25 → Digest

/-- Failure with the actual cache interpretation. All messages can be
chosen after seeing this interpretation. -/
def charged (a : Setup) (b : Registry) (f : Coins) (names : Names) :=
  ∃ w : Proof a, (Program a).win w.2 (f ∘ (labels b a).name w) ∧ registered b f w ∧
    ∀ i : Fin 25, ∀ t, atIndex b f w i.val = some t → (labels b a).name w t = names i

theorem detects {b : Registry} {names : Names} {f : Coins}
    (hp : Dialogue.Protected 25 (Program a)) (failure : charged a b f names) :
    ∃ i, read a b.rest (names i) (blank f (names i))
      ((inspect (names i)).read b.cache) (f (names i)) := by
  obtain ⟨w,win,reg,link⟩ := failure
  obtain ⟨i,hi,t,loc,_,hit⟩ := (Program a).cover hp _ _ win
  refine ⟨⟨i,hi⟩,?_⟩
  rw [← link ⟨i,hi⟩ t loc,blank,recovered reg hi loc]
  exact hit

variable (enc : X ↪ Bytes) (rest : SetupTail)

def failed (a : Setup) (f : Coins) (names : Names) (d : Memory X) :=
  ∀ free : d.CollisionFree,
    charged a (Registry.fromCache rest (cache enc d) ((HayateDatabase.free enc d).mp free)) f names

def mark (a : Setup) (names : V → Names) (i : Fin 25) :=
  rule a rest (fun v => names v i)


attribute [local irreducible] read inspect

theorem mark_hit {names : V → Names} {f : Coins} {v : V} {d : Memory X}
    (hp : Dialogue.Protected 25 (Program a)) (bad : failed enc rest a f (names v) d)
    (free : d.CollisionFree) :
    ∃ i, Rule.hit enc (mark rest a names i) f (v,d) := by
  obtain ⟨i,hit⟩ := detects hp (bad free)
  refine ⟨i,(Rule.on_free enc _ _ _ free).mpr ?_⟩
  simp only [mark,rule,Probe.map]
  dsimp only [Registry.fromCache] at hit
  exact hit

variable [DecidableEq X]

structure Ledger (X V : Type) [DecidableEq X] where
  names : V → Names
  log : Coins → V → Log X
  cap : ∀ f v, (loggedCells (log f v)).card ≤ 2^65

def ledger (a : Setup) (out : Ledger X V) : Transcript Digest Response X V where
  log := out.log
  cap := out.cap
  check f v := ∀ d, seen (out.log f v) d → failed enc rest a f (out.names v) d

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
