module
public import FormalProof4FHE.HasteBoots.HayateJointErasure

@[expose] public section
/-! All registered PBS roles are insensitive to the hidden
candidate pool when returning public verifier data. -/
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
set_option maxHeartbeats 250000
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

namespace Erased
open HayateErasedComponents (equality products zero)
open HayateErasure (bind map sequence)
variable (p q : Pool (Tuple r))

theorem product (u : HayateNative.Product r d n) :
    Same (Part.product p u).play (Part.product q u).play :=
  zero p q u.messages _

theorem plain (u : HayateSingle.Plain r d n t) :
    Same (Single.part p u).play (Single.part q u).play :=
  zero p q u.proof _

theorem fused (u : HayateNative.FusedGate r) :
    Same ((Part.equality p accTrack u.residual).thenDo (fun _ => Part.product p u.mono)).play
      ((Part.equality q accTrack u.residual).thenDo (fun _ => Part.product q u.mono)).play :=
  HayateErasure.bind (equality p q _ _ _) fun _ => map (product p q _)

theorem prefixed (u : HayateNative.Prefix r k n) :
    Same ((Part.product p u.mono).thenDo fun _ =>
      Part.equality p (fun _ : Fin k => Track.full 8) u.finalSum).play
      ((Part.product q u.mono).thenDo fun _ =>
        Part.equality q (fun _ : Fin k => Track.full 8) u.finalSum).play :=
  HayateErasure.bind (product p q _) fun _ => map (equality p q _ _ _)


theorem array {f : Fin n → Part p d X xs} {g : Fin n → Part q d X xs}
    (h : ∀ i, Same (f i).play (g i).play) :
    Same (Part.array f).play (Part.array g).play :=
  HayateErasure.sequence n h

theorem gates (u : Fin k → HayateNative.FusedGate r) :
    Same (Part.array (fun i => (Part.equality p accTrack (u i).residual).thenDo
      fun _ => Part.product p (u i).mono)).play
      (Part.array (fun i => (Part.equality q accTrack (u i).residual).thenDo
      fun _ => Part.product q (u i).mono)).play :=
  array p q fun i => fused p q (u i)

theorem outputs (u : Fin k → HayateNative.Product r 11 7) :
    Same (Part.array (fun i => Part.product p (u i))).play
      (Part.array (fun i => Part.product q (u i))).play :=
  array p q fun i => product p q (u i)

theorem inputs (u : Fin k → Source r 11 (Track.full 8).vars) :
    Same (Part.array (fun i => Part.equality p (fun _ : Unit => Track.full 8)
      (fun _ => u i))).play (Part.array (fun i => Part.equality q
      (fun _ : Unit => Track.full 8) (fun _ => u i))).play :=
  array p q fun _ => equality p q _ _ _

end Erased

namespace Spec
open HayateErasedComponents (equality products)
open HayateErasure (map sequence)
variable (b : HayateNative.Batch) (g : ℕ) (v : Version)

theorem fused_independent : (fused b g).independent := by
  intro w
  exact ⟨fun p q => products p q w.shared,
    fun p q x z => Erased.gates p q w.gates,fun _ _ _ _ => rfl⟩

theorem prefixed_independent : (prefixed b g).independent := by
  intro w
  exact ⟨fun p q => products p q w.shared,
    fun p q x z => Erased.prefixed p q w.extra,fun _ _ _ _ => rfl⟩

theorem switching_independent : (switching b g v).independent := by
  intro w
  exact ⟨fun p q => HayateErasure.bind (Erased.inputs p q w.input)
      (fun _ => map (products p q w.shared)),
    fun p q x z => Erased.outputs p q w.extracts,
    fun _ _ _ _ => rfl⟩

theorem single16_independent : (single16 g).independent := by
  intro w
  exact ⟨fun p q => Erased.plain p q w.product,
    fun p q x z => Erased.fused p q w.gate,fun _ _ _ _ => rfl⟩

theorem single17_independent : (single17 g).independent := by
  intro w
  exact ⟨fun p q => Erased.plain p q w.product,
    fun p q x z => Erased.prefixed p q w.gate,fun _ _ _ _ => rfl⟩

theorem singleSwitch_independent : (singleSwitch g v).independent := by
  intro w
  exact ⟨fun p q => HayateErasure.bind (equality p q _ _ _) fun _ => map (Erased.plain p q w.product),
    fun p q x z => Erased.product p q w.extract,fun _ _ _ _ => rfl⟩

end Spec
end Replay
end Circuit

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
