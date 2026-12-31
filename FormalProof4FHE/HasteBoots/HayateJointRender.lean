module
public import FormalProof4FHE.HasteBoots.HayateJointSheet

@[expose] public section
/-! Construct the data for each verifier request using only
the active phase and its past responses. BatchFold rounds never expose
the unannounced suffix of the Round messages. -/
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

namespace Spec
variable (s : Spec i k goal) (a : Setup)

def render (w : s.Data) (l : List HayateProfiles.Tape) : (s.frames a).Data :=
  let u := w.group a
  let v := s.role w.body
  let n := (calls s.j s.n s.xs s.ys).length
  if l.length < n then
    if l.length < s.xs.length then
      .inl (.inl (l,s.front.view u l))
    else
      let past := l.drop s.xs.length
      let x := (v.early u.1).play.run l
      let tasks := (v.registry x).data
      if past.length < (HayateGkr.calls s.j s.n).length then
        .inl (.inr (.inl (past,(HayateGkrPrefix.guide s.width s.height).view (u.1,tasks) past)))
      else
        let suffix := past.drop (HayateGkr.calls s.j s.n).length
        let out := (tasks.play u.1).run past
        .inl (.inr (.inr (suffix,s.back.view ((u,x),out) suffix)))
  else
    let past := l.drop n
    .inr (past,⟨w.size,w.data.word,HayateBatchPrefix.visible w.batch past.length⟩)

theorem shows (w : s.Data) (l : List HayateProfiles.Tape) :
    (s.frames a).shows w l (s.render a w l) := by
  unfold render
  dsimp only
  by_cases start : l.length < (calls s.j s.n s.xs s.ys).length
  · erw [ite_eq_left start]
    by_cases before : l.length < s.xs.length
    · erw [ite_eq_left before]
      exact ⟨start,before,rfl⟩
    erw [ite_eq_right before]
    by_cases mid : (l.drop s.xs.length).length < (HayateGkr.calls s.j s.n).length
    · erw [ite_eq_left mid]
      exact ⟨start,Nat.le_of_not_lt before,mid,rfl⟩
    erw [ite_eq_right mid]
    exact ⟨start,Nat.le_of_not_lt before,Nat.le_of_not_lt mid,rfl⟩
  erw [ite_eq_right start]
  exact ⟨Nat.le_of_not_lt start,rfl⟩

end Spec
end Replay
end Circuit

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
