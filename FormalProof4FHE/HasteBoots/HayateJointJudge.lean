module
public import FormalProof4FHE.HasteBoots.HayateJointAdmit
public import FormalProof4FHE.HasteBoots.HayateExtractor

@[expose] public section
/-! Both registered roles run with one statement and one hash log.
The bad event includes exhausted outer samplers. On its complement
the public extractor returns the unique execution for the statement. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open NativeFields HayateDesign
open HayateGoldSix (K)
open HayateSparse (Trace)
open HayateBundles (Tuple)
open HayateReadOpening (Entry)
open HayateCubic (Pool)
open HayateChecks (Log Safe)
open HayateScript (Script Runs)
open HayateRouting (native)
open HayateBase (up phi)
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1024

namespace Circuit

open HayateAtomic (V)
open HayatePacked (nodes Shape)
open HayateMatrix (Source Certificate Point)
open HayateRegistry (Registry)
open HayateGkr (Output)
open HayateEquality (Track)

variable {r d t n g j : ℕ} {xs ys : List Bool} {X Y J T : Type}

open HayateGuide (Guide mapped)
open HayatePresentation (View)
open HayateStagePrefix (Size)
open HayateComponentPrefix (Group pair)
open HayateHalting (Fits)

variable {i : Fin 6} {a : Setup} {P : Type}

namespace Replay

open HayateSchedule (mainEarly fusedLate prefixLate keyEarly keyLate)
open HayatePackedPrefix (shared)
open HayateNative (accTrack KeyOut)

open HayateLocations (Version)
open HayatePackedCertificates (blind key)
open HayatePayload (Stream)

variable {k : ℕ} {goal : Statement k → Prop}


open Experiment (Table pcs outer)
open HayateSide (Memory Visible Space)
open HayateConsistency (seen agrees)
open HayateExceptions (loss)
open HayateRequests (Reader)
open HayateDatabase (cache)
open Wire (Bytes)
open Wire.Replay (Feed)
open Wire.Replay (Names Coins SetupTail frozen Covers)
open Verifier (Packet)

variable {D χ B : Type} [DecidableEq D] {dense : ℕ}

open Experiment (Record Clean Process supported)
open HayateLogTransfer (chance observed)
open HayateAverage (mean)
open HayateExtractor (recover evaluate)

abbrev Rotation (k : ℕ) := Spec 2 k HayateCircuit.Claim.main
abbrev Key (k : ℕ) := Spec 0 k HayateCircuit.Claim.key

variable [DecidableEq χ] {m : Rotation k} {s : Key k}

open Quantum OracleSpec in
structure Judge (D χ V : Type) [DecidableEq D] [DecidableEq χ] (a : Setup)
    (m : Rotation k) (s : Key k) where
  main : Reader D V (m.frames a)
  key : Reader D V (s.frames a)
  rotNames : V → Names
  swNames : V → Names
  log : Experiment.Table D → V → HayateConsistency.Log χ
  cap : ∀ f z, (loggedCells (log f z)).card ≤ 2^65

namespace Judge

section
variable {W : Type}
variable (v : Judge D χ W a m s) (enc : χ ↪ Bytes) (rest : SetupTail)
    (f : Experiment.Table D) (z : W)

def record : Record D χ W m.schedule s.schedule :=
  ⟨v.main.tests,v.key.tests,m.budget,s.budget,v.rotNames,v.swNames,v.log,v.cap⟩

/-- The reported answers rule out every collision-free record that contains them.
Only the entries in this log are tested. -/
def clashed := ∀ d : Memory χ, seen (v.log f z) d → ¬d.CollisionFree

def halted := v.main.stopped (outer f) z ∨ v.key.stopped (outer f) z ∨ v.clashed f z

def accepts (dense : ℕ) (c : Statement k) :=
  ∃ page, m.admitted v.main enc rest f z dense (v.rotNames z) (v.log f z) c page ∧
    s.admitted v.key enc rest f z dense (v.swNames z) (v.log f z) c page

def breach (dense : ℕ) :=
  v.halted f z ∨ ∃ c, v.accepts enc rest f z dense c ∧ HayateSecurity.fails c

def missed (dense : ℕ) :=
  v.halted f z ∨ ∃ c, v.accepts enc rest f z dense c ∧ HayateExtractor.recover c = none

theorem same : v.missed enc rest f z dense ↔ v.breach enc rest f z dense := by
  simp only [missed,breach,HayateExtractor.failure]

end

variable (v : Judge D χ (Visible χ B) a m s) (enc : χ ↪ Bytes) (rest : SetupTail)
    (f : Experiment.Table D) (z : Visible χ B)

variable {d : Memory χ}
    (clean : Experiment.Clean enc (Seed.parse dense) rest v.record a f z d)
include clean

theorem uninterrupted : ¬v.halted f z :=
  not_or.mpr ⟨HayateRequests.Reader.uninterrupted (outer f) enc v.main (z,d) clean.free clean.rot,
    not_or.mpr ⟨HayateRequests.Reader.uninterrupted (outer f) enc v.key (z,d) clean.free clean.sw,
      fun clash => clash d clean.seen clean.free⟩⟩

theorem recover_roles {c : Statement k} (ok : v.accepts enc rest f z dense c) :
    c.main ∧ c.key := by
  obtain ⟨page,rot,sw⟩ := ok
  exact ⟨m.restore v.main enc rest f z clean.good clean.seen clean.rot clean.main rot,
    s.restore v.key enc rest f z clean.good clean.seen clean.sw clean.key sw⟩

theorem canonical {c : Statement k} (ok : v.accepts enc rest f z dense c) :
    integrity c ∧ HayateExtractor.recover c = some (HayateExtractor.evaluate c.statement) := by
  obtain ⟨hm,hk⟩ := v.recover_roles enc rest f z clean ok
  refine ⟨finish hm hk,?_⟩
  have issue := (HayateExtractor.iff_issued c).mp (c.faithful_of hm hk)
  exact (congrArg HayateExtractor.recover issue).trans (HayateExtractor.issued _)

theorem secured : ¬v.breach enc rest f z dense := by
  rintro (halt|⟨c,pass,bad⟩)
  · exact v.uninterrupted enc rest f z clean halt
  obtain ⟨hm,hk⟩ := v.recover_roles enc rest f z clean pass
  exact HayateSecurity.no_failure c hm hk bad

end Judge
end Replay
end Circuit

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
