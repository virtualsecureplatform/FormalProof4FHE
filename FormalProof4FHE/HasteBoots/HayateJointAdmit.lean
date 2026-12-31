module
public import FormalProof4FHE.HasteBoots.HayateJointSpec
public import FormalProof4FHE.HasteBoots.HayateJointSupport

@[expose] public section
/-! Relate an accepted arbitrary packet to its reached circuit
script. Width is checked against the actual row count. A single
recorded prefix at every draw suffices for the replay proof. -/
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

inductive PacketAt (a : Setup) : Fin 6 → Type where
  | main : Verifier.Main a → PacketAt a 2
  | key : Verifier.Key a → PacketAt a 0

namespace PacketAt

def raw : {i : Fin 6} → PacketAt a i → Verifier.Opening a
  | _, .main pf => .inr pf
  | _, .key pf => .inl pf

def same {r : ℕ} (b : Wire.Registry) : {i : Fin 6} → PacketAt a i → Channel i r → Prop
  | _, .main pf, c => ∃ h : pf.width.val+1 = r, h ▸ Channel.packet pf b = c
  | _, .key pf, c => ∃ h : pf.width.val+1 = r, h ▸ Channel.packet pf b = c

theorem opened {pf : PacketAt a i} {api : Wire.Backend} {f : Feed} {b : Wire.Registry}
    {c : Channel i r} (h : pf.raw.found api f b) (eq : pf.same b c) : c.opened a := by
  cases pf with
  | main pf =>
    obtain ⟨rfl,rfl⟩ := eq
    exact Channel.extracted (pf := pf) (a := a) (src := PublicCoin.rotateSource liveRoots a)
      (api := api) (f := f) (role := true) (b := b) h
  | key pf =>
    obtain ⟨rfl,rfl⟩ := eq
    exact Channel.extracted (pf := pf) (a := a) (src := PublicCoin.switchSource liveRoots a)
      (api := api) (f := f) (role := false) (b := b) h

end PacketAt

namespace Spec
section
variable {W : Type}
variable (s : Spec i k goal) (rdr : Reader D W (s.frames a))
    (enc : χ ↪ Bytes) (rest : SetupTail) (f : Experiment.Table D) (z : W)

def interprets (c : Statement k) (page : Stream) (b : Wire.Registry) (pf : PacketAt a i) :=
  ∃ w : s.Data, let res := (s.run a w).run (rdr.raw (outer f) z)
    pf.same b w.data ∧ rdr.displayed (outer f) z b.cache w ∧
    accepts (i := i) s.role a w res ∧ s.register w.body res.1 c page ∧
    pinned a i w.data.word (s.pub c)

def admitted (dense : ℕ) (names : Names) (log : HayateConsistency.Log χ)
    (c : Statement k) (page : Stream) :=
  ∃ (pf : PacketAt a i) (api : Wire.Backend) (more : Coins) (endState : Wire.Replay.Cursor),
    pf.raw.issued dense ∧ pf.raw.verify api ⟨pcs f,more⟩ rest = .done endState ∧
    names = endState.names ∧ Covers enc log api.hash endState ∧
    ∀ d : Memory χ, seen log d → ∀ free : d.CollisionFree,
      s.interprets rdr f z c page (frozen enc rest d free) pf

end

variable (s : Spec i k goal) (rdr : Reader D (Visible χ B) (s.frames a))
    (enc : χ ↪ Bytes) (rest : SetupTail) (f : Experiment.Table D) (z : Visible χ B)

theorem restore {d : Memory χ} {log : HayateConsistency.Log χ} {names : Names}
    {c : Statement k} {page : Stream} (good : Good liveRoots a)
    (keep : seen log d) (clean : ¬HayateExceptions.loss enc rdr.tests (outer f) (z,d))
    (known : Verifier.extractsAll enc (Seed.parse dense) rest a (pcs f) names log d)
    (h : s.admitted rdr enc rest f z dense names log c page) : goal c := by
  obtain ⟨pf,api,more,e,issued,run,eq,calls,all⟩ := h
  obtain ⟨free,each⟩ := Verifier.apply_extractor known
  have found := each api more pf.raw e issued run eq calls
  obtain ⟨w,same,display,checks,reg,fixed⟩ := all d keep free
  have safe := HayateRequests.Reader.safe (outer f) enc rdr (z,d) free clean display
  exact s.proves good safe reg
    ⟨fixed,verifies (i := i) s.role a (rdr.runs (outer f) z w) checks,
      PacketAt.opened found same⟩

end Spec
end Replay
end Circuit

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
