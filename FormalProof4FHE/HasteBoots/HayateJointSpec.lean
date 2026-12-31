module
public import FormalProof4FHE.HasteBoots.HayateJointSchedule

@[expose] public section
/-! Bundle the monitored scripts with their public registration
and exact algebraic conclusions. All six cases use the same interface.
The target predicate enters only the soundness theorem. -/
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


structure Spec (i : Fin 6) (k : ℕ) (goal : Statement k → Prop) where
  r : ℕ
  g : ℕ
  j : ℕ
  n : ℕ
  X : Type
  Y : Type
  xs : List Bool
  ys : List Bool
  P : Type
  role : P → Role r (stage i).K.log2 g j n X Y xs ys
  pub : Statement k → HayateAffine.Public r
  register : P → Result X Y j n → Statement k → Stream → Prop
  front : Early (i := i) role
  back : Late (i := i) role
  width : j+1 ≤ 18
  height : n+1 ≤ 31
  budget : Fits (bill j n (stage i).K.log2 xs ys)
  proves : ∀ {a : Setup} {log : Log} {v z c page channel}, Good liveRoots a → Safe log →
    register v z c page → Passed (i := i) (role v) z channel (pub c) a log → goal c

namespace Spec

variable (s : Spec i k goal)

abbrev schedule := bill s.j s.n (stage i).K.log2 s.xs s.ys

abbrev Data := Input s.P i s.r

abbrev run (a : Setup) := play (i := i) s.role a

def frames (a : Setup) : View (s.run a) :=
  view (i := i) s.role a s.front s.back s.width s.height

variable (b : HayateNative.Batch) (g : ℕ)

def fused : Spec 2 b.gates HayateCircuit.Claim.main where
  r := b.rows16
  g := g
  j := 17
  n := 20+b.bits
  X := HayateProducts.Result 17
  Y := HayateNative.FusedOut b.gates
  xs := mainEarly
  ys := fusedLate b.gates
  P := Fused b g
  role := Fused.role
  pub := blind .fused
  register := Fused.Registered
  front := first16 b
  back := last16 b
  width := by decide
  height := by have := b.limits.1; omega
  budget := (fits b).1
  proves := Fused.recover

def prefixed : Spec 2 b.gates HayateCircuit.Claim.main where
  r := b.rows17
  g := g
  j := 17
  n := 20+b.bits
  X := HayateProducts.Result 17
  Y := HayateNative.PrefixOut b.bits
  xs := mainEarly
  ys := prefixLate b.bits
  P := Prefixed b g
  role := Prefixed.role
  pub := blind .prefixed
  register := Prefixed.Registered
  front := first17 b
  back := last17 b
  width := by decide
  height := by have := b.limits.1; omega
  budget := (fits b).2.1
  proves := Prefixed.recover

def switching (ver : Version) : Spec 0 b.gates HayateCircuit.Claim.key where
  r := b.keyRows
  g := g
  j := 12
  n := 10+b.bits
  X := KeyOut b.gates
  Y := Fin b.gates → HayateZero.Result 7
  xs := keyEarly b.gates
  ys := keyLate b.gates
  P := Switching b g
  role := Switching.role
  pub := key ver
  register := fun v z c page => v.Registered z c page ver
  front := firstKey b
  back := lastKey b
  width := by decide
  height := by have := b.limits.1; omega
  budget := (fits b).2.2
  proves := Switching.recover

def single16 : Spec 2 1 HayateCircuit.Claim.main where
  r := 162
  g := g
  j := 17
  n := 20
  X := HayateSingle.mainX
  Y := HayateSingle.fusedY
  xs := HayateSingle.mainEarly
  ys := HayateSingle.fusedLate
  P := Single.Fused g
  role := Single.Fused.role
  pub := blind .fused
  register := Single.Fused.Registered
  front := start16
  back := end16
  width := by decide
  height := by decide
  budget := single.1
  proves := Single.Fused.recover

def single17 : Spec 2 1 HayateCircuit.Claim.main where
  r := 156
  g := g
  j := 17
  n := 20
  X := HayateSingle.mainX
  Y := HayateSingle.prefixY
  xs := HayateSingle.mainEarly
  ys := HayateSingle.prefixLate
  P := Single.Prefixed g
  role := Single.Prefixed.role
  pub := blind .prefixed
  register := Single.Prefixed.Registered
  front := start17
  back := end17
  width := by decide
  height := by decide
  budget := single.2.1
  proves := Single.Prefixed.recover

def singleSwitch (ver : Version) : Spec 0 1 HayateCircuit.Claim.key where
  r := 39
  g := g
  j := 12
  n := 10
  X := HayateSingle.keyX
  Y := HayateSingle.keyY
  xs := HayateSingle.keyEarly
  ys := HayateSingle.keyLate
  P := Single.Switching g
  role := Single.Switching.role
  pub := key ver
  register := fun v z c page => v.Registered z c page ver
  front := startKey
  back := endKey
  width := by decide
  height := by decide
  budget := single.2.2
  proves := Single.Switching.recover

end Spec
end Replay
end Circuit

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
