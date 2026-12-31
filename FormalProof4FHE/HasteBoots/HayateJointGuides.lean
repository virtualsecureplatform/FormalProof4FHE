module
public import FormalProof4FHE.HasteBoots.HayateJointScripts

@[expose] public section
/-! Field by field projections of the native PBS checks.
Reuse the packed and lookup prefix proofs without any Reed–Solomon
assumption on the pool. -/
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

variable (b : HayateNative.Batch)

abbrev MainInput (P : Type) (e : ℕ) (r : ℕ) :=
  (Group r P × HayateProducts.Result 17) × Output 17 (20+e)
abbrev KeyInput (b : HayateNative.Batch) (g : ℕ) :=
  (Group b.keyRows (Switching b g) × KeyOut b.gates) × Output 12 (10+b.bits)

def first16 : Early (i := 2) (Fused.role (g := g) (b := b)) :=
  (shared (r := b.rows16) (d := 18) (n := 17) (t := 16) (g := b.pred)).pull
    (fun z : Group b.rows16 (Fused b g) => (z.1,z.2.shared))

def first17 : Early (i := 2) (Prefixed.role (g := g) (b := b)) :=
  (shared (r := b.rows17) (d := 18) (n := 17) (t := 16) (g := b.pred)).pull
    (fun z : Group b.rows17 (Prefixed b g) => (z.1,z.2.shared))

def firstKey : Early (i := 0) (Switching.role (g := g) (b := b)) := by
  let challenge := HayateComponentPrefix.input (bs := []) (r := b.keyRows)
  let u := shared (r := b.keyRows) (d := 11) (n := 7) (t := 13) (g := b.pred)
  refine pair ?_ (u.pull (fun z : Group b.keyRows (Switching b g) => (z.1,z.2.shared)))
  refine Guide.sequence b.gates (fun z : Group b.keyRows (Switching b g) => fun i =>
    (Part.equality z.1 (fun _ : Unit => Track.full 8) (fun _ => z.2.input i)).play) ?_
  intro i
  exact challenge.pull (fun z : Group b.keyRows (Switching b g) => (z.1,z.2.input i))

def last16 : Late (i := 2) (Fused.role (g := g) (b := b)) := by
  refine Guide.sequence b.gates (fun z : MainInput (Fused b g) b.bits b.rows16 => fun i =>
    ((Part.equality z.1.1.1 accTrack (z.1.1.2.gates i).residual).thenDo
     (fun _ => Part.product z.1.1.1 (z.1.1.2.gates i).mono)).play) ?_
  intro i
  exact (HayateComponentPrefix.fused (bs := []) (r := b.rows16)).pull
    (fun z : MainInput (Fused b g) b.bits b.rows16 => (z.1.1.1,z.1.1.2.gates i))

def last17 : Late (i := 2) (Prefixed.role (g := g) (b := b)) :=
  (HayateComponentPrefix.prefixed (bs := []) (r := b.rows17) (k := b.gates) (e := b.bits)).pull
    (fun z : MainInput (Prefixed b g) b.bits b.rows17 => (z.1.1.1,z.1.1.2.extra))

def lastKey : Late (i := 0) (Switching.role (g := g) (b := b)) := by
  refine Guide.sequence b.gates (fun z : KeyInput b g => fun i =>
    (Part.product z.1.1.1 (z.1.1.2.extracts i)).play) ?_
  intro i
  exact (HayateComponentPrefix.product (bs := []) (r := b.keyRows) (d := 11) (n := 7)).pull
    (fun z : KeyInput b g => (z.1.1.1,z.1.1.2.extracts i))

def start16 : Early (i := 2) (Single.Fused.role (g := g)) :=
  (HayateComponentPrefix.plain (bs := []) (r := 162) (d := 18) (n := 17) (t := 16)).pull
    (fun z : Group 162 (Single.Fused g) => (z.1,z.2.product))

def start17 : Early (i := 2) (Single.Prefixed.role (g := g)) :=
  (HayateComponentPrefix.plain (bs := []) (r := 156) (d := 18) (n := 17) (t := 16)).pull
    (fun z : Group 156 (Single.Prefixed g) => (z.1,z.2.product))

def startKey : Early (i := 0) (Single.Switching.role (g := g)) :=
  pair ((HayateComponentPrefix.input (bs := []) (r := 39)).pull
      (fun z : Group 39 (Single.Switching g) => (z.1,z.2.input)))
    ((HayateComponentPrefix.plain (bs := []) (r := 39) (d := 11) (n := 7) (t := 13)).pull
      (fun z : Group 39 (Single.Switching g) => (z.1,z.2.product)))

abbrev SingleInput (P : Type) (r : ℕ) := (Group r P × HayateSingle.mainX) × Output 17 20

def end16 : Late (i := 2) (Single.Fused.role (g := g)) :=
  (HayateComponentPrefix.fused (bs := []) (r := 162)).pull
    (fun z : SingleInput (Single.Fused g) 162 => (z.1.1.1,z.1.1.2.gate))

def end17 : Late (i := 2) (Single.Prefixed.role (g := g)) :=
  (HayateComponentPrefix.prefixed (bs := []) (r := 156) (k := 1) (e := 0)).pull
    (fun z : SingleInput (Single.Prefixed g) 156 => (z.1.1.1,z.1.1.2.gate))

def endKey : Late (i := 0) (Single.Switching.role (g := g)) :=
  (HayateComponentPrefix.product (bs := []) (r := 39) (d := 11) (n := 7)).pull
    (fun z : (Group 39 (Single.Switching g) × HayateSingle.keyX) × Output 12 10 =>
      (z.1.1.1,z.1.1.2.extract))

end Replay
end Circuit

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
