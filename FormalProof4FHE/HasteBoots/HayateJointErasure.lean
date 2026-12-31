module
public import FormalProof4FHE.HasteBoots.HayateJointSpec
public import FormalProof4FHE.HasteBoots.HayateErasedComponents

@[expose] public section
/-! Erase the database from the returned circuit and BatchFold
values. The tests depend on the candidate pool, while the messages seen
by the verifier and the verifier outputs depend only on the tapes. -/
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

theorem loop_same (n : ℕ) (u v : Tests n) : Same (loop n u) (loop n v) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro l
    rw [loop,loop,Script.run,Script.run]
    exact HayateErasure.map (ih _ _) _

theorem last_same (a : Setup) (s : Size) (c : Channel i r)
    (b : s.Sparse (stage i).K.log2 r) (y : Word i r) (l : List HayateProfiles.Tape) :
    (last a s c b).run l = (last a s {c with word := y} b).run l := by
  unfold last Batch.program
  simp only [HayateRepresentable.mapped]
  rw [loop_same _ _ (Batch.tests a y b) l]

structure Invariant (v : Role r d g j n X Y xs ys) : Prop where
  first : ∀ p q, Same (v.early p).play (v.early q).play
  last : ∀ p q x z, Same (v.late p x z).play (v.late q x z).play
  checks : ∀ p q z e, v.checks p z e = v.checks q z e

theorem Invariant.same {v : Role r d g j n X Y xs ys} (h : Invariant v)
    (p q : Pool (Tuple r)) : Same (v.play p) (v.play q) :=
  HayateErasure.bind (h.first _ _) fun x =>
    HayateErasure.bind (HayateErasure.gkr p q _) fun z => HayateErasure.map (h.last _ _ x z)

namespace Spec

def independent (s : Spec i k goal) := ∀ v, Invariant (s.role v)

def replace (w : Input P i r) (y : Word i r) : Input P i r :=
  { w with data := { w.data with word := y } }

theorem run_same {s : Spec i k goal} (h : s.independent) (a : Setup)
    (w : s.Data) (y : Word i s.r) (l : List HayateProfiles.Tape) :
    (s.run a w).run l = (s.run a (replace w y)).run l := by
  unfold run play bill
  rw [serial,serial,HayateRepresentable.mapped,HayateRepresentable.mapped,
    (h w.body).same _ ((replace w y).group a).1,last_same _ _ _ _ y]
  rfl

end Spec
end Replay
end Circuit

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
