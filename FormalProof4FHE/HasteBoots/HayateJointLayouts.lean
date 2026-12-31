module
public import FormalProof4FHE.HasteBoots.HayateJointReceipt
public import FormalProof4FHE.HasteBoots.HayatePackedCertificates

@[expose] public section
/-! Projected PBS uses the native early and late scripts and
one joint opening per role. Only the registry and its physical layout
are needed from the lookup backend. -/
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

open HayateNative (FusedGate FusedOut Prefix PrefixOut KeyOut accTrack Product)
open HayateAffine (Public)
open HayateSchedule (mainEarly fusedLate prefixLate keyEarly keyLate)
open HayateLocations (Version)
open HayateLookupSources (rotationPlan switchingPlan)
open HayateMultiplicity (Provided)
open HayatePayload (Stream)
open HayatePackedReader (gate sums extract)
open HayatePackedCertificates (blind key)

variable {a : Setup} {log : Log} {b : HayateNative.Batch}

abbrev Statement := HayateCircuit.Claim

variable {i : Fin 6}

structure Passed (v : Role r (stage i).K.log2 g j n X Y xs ys)
    (z : Result X Y j n) (c : Channel i r) (pub : Public r) (a : Setup) (log : Log) : Prop where
  fixed : pinned a i c.word pub
  checks : v.verifies z c a log
  opening : c.opened a

theorem Passed.witness {v : Role r (stage i).K.log2 g j n X Y xs ys} {z : Result X Y j n}
    {c : Channel i r} {pub : Public r} (pass : Passed v z c pub a log)
    (good : Good liveRoots a) (first : i = 0 ∨ i = 2) (safe : Safe log) :
    ∃ u, HayateRouting.native (stage i).K.log2 u ∧ HayateAffine.agrees (stage i).K.log2 u pub ∧
      v.holds (pool a i c.word) z u := by
  obtain ⟨u,mem,h⟩ := v.authenticated z c good first safe pass.checks pass.opening
  exact ⟨u,native_pool mem,public_rows good pass.fixed mem,h⟩

structure Backend (r d g j n : ℕ) (X : Type) (layout : HayateStack.Layout) where
  registry : X → Registry r d g j n
  address : ∀ x, (registry x).layout = layout

structure Fused (b : HayateNative.Batch) (g : ℕ) where
  shared : HayateProducts.Proof b.rows16 18 17 16 b.pred
  gates : Fin b.gates → FusedGate b.rows16
  backend : Backend b.rows16 18 g 17 (20+b.bits) (HayateProducts.Result 17)
    (HayateStack.roundOuter b.bits)

structure Prefixed (b : HayateNative.Batch) (g : ℕ) where
  shared : HayateProducts.Proof b.rows17 18 17 16 b.pred
  extra : Prefix b.rows17 b.gates b.bits
  backend : Backend b.rows17 18 g 17 (20+b.bits) (HayateProducts.Result 17)
    (HayateStack.roundOuter b.bits)

structure Switching (b : HayateNative.Batch) (g : ℕ) where
  input : Fin b.gates → Source b.keyRows 11 (Track.full 8).vars
  shared : HayateProducts.Proof b.keyRows 11 7 13 b.pred
  extracts : Fin b.gates → Product b.keyRows 11 7
  backend : Backend b.keyRows 11 g 12 (10+b.bits) (KeyOut b.gates) (HayateStack.switching b.bits)

abbrev FusedResult (b : HayateNative.Batch) :=
  Result (HayateProducts.Result 17) (FusedOut b.gates) 17 (20+b.bits)

abbrev PrefixResult (b : HayateNative.Batch) :=
  Result (HayateProducts.Result 17) (PrefixOut b.bits) 17 (20+b.bits)

abbrev KeyResult (b : HayateNative.Batch) :=
  Result (KeyOut b.gates) (Fin b.gates → HayateZero.Result 7) 12 (10+b.bits)

def Fused.role (v : Fused b g) : Role b.rows16 18 g 17 (20+b.bits)
    (HayateProducts.Result 17) (FusedOut b.gates) mainEarly (fusedLate b.gates) :=
  ⟨fun p => Part.products p v.shared,v.backend.registry,fun p _ _ => Part.array (fun i =>
    (Part.equality p accTrack (v.gates i).residual).thenDo
      (fun _ => Part.product p (v.gates i).mono))⟩

def Prefixed.role (v : Prefixed b g) : Role b.rows17 18 g 17 (20+b.bits)
    (HayateProducts.Result 17) (PrefixOut b.bits) mainEarly (prefixLate b.bits) :=
  ⟨fun p => Part.products p v.shared,v.backend.registry,fun p _ _ =>
    (Part.product p v.extra.mono).thenDo fun _ =>
      Part.equality p (fun _ : Fin b.gates => Track.full 8) v.extra.finalSum⟩

def Switching.role (v : Switching b g) : Role b.keyRows 11 g 12 (10+b.bits)
    (KeyOut b.gates) (Fin b.gates → HayateZero.Result 7) (keyEarly b.gates) (keyLate b.gates) :=
  ⟨fun p => (Part.array (fun i => Part.equality p (fun _ : Unit => Track.full 8)
      (fun _ => v.input i))).thenDo (fun _ => Part.products p v.shared),v.backend.registry,
    fun p _ _ => Part.array (fun i => Part.product p (v.extracts i))⟩

end Circuit

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
