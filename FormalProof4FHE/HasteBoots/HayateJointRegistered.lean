module
public import FormalProof4FHE.HasteBoots.HayateJointShown
public import FormalProof4FHE.HasteBoots.HayateJointTarget
public import FormalProof4FHE.HasteBoots.HayateJointIndependent

@[expose] public section
/-! Reduce the replay requirement to evidence from one run.
No collision-free database, candidate word, or authenticated witness
is an input to the certificate. -/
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


open HayateProfiles (Tape)
open HayateErasure (Same)
open HayateRepresentable (serial)
open HayateLoop (loop Tests)

open WhirMultiProof (Cache)
open NativeRootMessage (Digest)
open Wire (Bytes)
open Wire.Replay (SetupTail)
open HayateConsistency (seen)
open HayateSide (Memory)
open Verifier (Packet)
open Experiment (Table pcs outer)
open HayateRequests (Reader)
open Joint.Early (Preview)
variable {D χ B W : Type} [DecidableEq D] {dense : ℕ}

open HayateProfiles (Tape)
open HayateHistory (Page)
open HayateFollow (Decoder)
open HayateInstructions (Request Label)
open HayateDatabase (cache)
open Joint.Early (Header Recorded)

namespace Spec
variable {s : Spec i k goal}
namespace Scanner
variable {v : s.Scanner a D} {rest : SetupTail} {ns : W → Fin s.schedule.length → D}
    {f : D → HayateProfiles.Tape} {z : W} {paper : s.Paper}
    {d : Memory χ} {enc : χ ↪ Bytes} {log : HayateConsistency.Log χ}

open Wire.Replay (Names Feed Coins Cursor Covers frozen)

def checked (v : s.Scanner a D) (rest : SetupTail) (ns : W → Fin s.schedule.length → D)
    (enc : χ ↪ Bytes) (f : Experiment.Table D) (z : W) (dense : ℕ) (names : Names)
    (log : HayateConsistency.Log χ) (c : Statement k) (page : Stream) :=
  ∃ (pf : PacketAt a i) (api : Wire.Backend) (more : Coins) (endState : Cursor)
    (p : s.Paper), pf.raw.issued dense ∧ pf.target = p.target ∧
    pf.raw.verify api ⟨pcs f,more⟩ rest = .done endState ∧
    names = endState.names ∧ Covers enc log api.hash endState ∧
    PublicRows.registration a i api.hash enc log p.layout (s.pub c) ∧
    p.checked a ((v.reader rest ns).raw (outer f) z) c page ∧
    traced v ns (outer f) z enc log p

theorem admit {e : Experiment.Table D} {names : Names} {c : Statement k} {page : Stream}
    (indep : s.independent) (h : v.checked rest ns enc e z dense names log c page) :
    s.admitted (v.reader rest ns) enc rest e z dense names log c page := by
  obtain ⟨pf,api,more,endState,p,issued,aligned,success,eq,calls,reg,pass,order⟩ := h
  refine ⟨pf,api,more,endState,issued,success,eq,calls,?_⟩
  intro d record free
  let input := p.input (p.layout.source i (cache enc d))
  have checks := p.replay _ _ indep pass (cache enc d)
  exact ⟨input,Paper.aligned aligned (frozen enc rest d free),
    displayed pf.depth (Paper.fits aligned) order record free,
    checks.1,checks.2,PublicRows.registered reg record rest free⟩

end Scanner
end Spec
end Replay
end Circuit

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
