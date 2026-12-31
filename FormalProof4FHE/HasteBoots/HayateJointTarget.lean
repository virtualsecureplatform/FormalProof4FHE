module
public import FormalProof4FHE.HasteBoots.HayateJointSheet

@[expose] public section
/-! Check packet arity, evaluation point, targets and directory
once. Transport the equality to a channel at any compressed database. -/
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

namespace PacketAt

structure Target (i : Fin 6) (r : ℕ) where
  layout : Layout r
  point : Joint.Point i
  values : Scales r Ext

abbrev Output (i : Fin 6) := Σ r, Target i r

def tag {q : Plan K} {tail : Route q} (p : Packet i tail) : Output i :=
  ⟨p.width.val+1,p.layout,p.point,p.targets⟩

def target : {i : Fin 6} → PacketAt a i → Output i
  | _, .main pf => tag pf
  | _, .key pf => tag pf

theorem depth (pf : PacketAt a i) : FirstDepth i := by
  cases pf <;> unfold FirstDepth <;> decide +kernel

theorem fits (pf : PacketAt a i) : pf.target.fst ≤ 1024 := by
  cases pf with
  | main pf => exact pf.width.isLt
  | key pf => exact pf.width.isLt

def Target.channel (t : Target i r) (b : Wire.Registry) : Channel i r :=
  ⟨t.layout.source i b.cache,t.point,t.values⟩

theorem aligned {pf : PacketAt a i} {t : Target i r} (eq : pf.target = ⟨r,t⟩)
    (b : Wire.Registry) : pf.same b (t.channel b) := by
  cases pf with
  | main pf =>
    obtain ⟨rfl,h⟩ := Sigma.mk.inj eq
    obtain rfl := eq_of_heq h
    exact ⟨rfl,rfl⟩
  | key pf =>
    obtain ⟨rfl,h⟩ := Sigma.mk.inj eq
    obtain rfl := eq_of_heq h
    exact ⟨rfl,rfl⟩

end PacketAt

namespace Spec.Paper
variable {s : Spec i k goal}

def target (p : s.Paper) : PacketAt.Output i := ⟨s.r,p.layout,p.point,p.values⟩

theorem fits {p : s.Paper} {pf : PacketAt a i} (eq : pf.target = p.target) : s.r ≤ 1024 :=
  (congrArg Sigma.fst eq).symm.trans_le pf.fits

theorem aligned {p : s.Paper} {pf : PacketAt a i} (eq : pf.target = p.target)
    (b : Wire.Registry) :
    pf.same b (p.input (p.layout.source i b.cache)).data :=
  PacketAt.aligned (t := ⟨p.layout,p.point,p.values⟩) eq b

end Spec.Paper
end Replay
end Circuit

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
