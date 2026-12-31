module
public import FormalProof4FHE.HasteBoots.HayateJointPBS

@[expose] public section
/-! The single-gate verifier omits the shared-key fold. Its one
product is checked directly. Use its own row order for the fused case. -/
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
open HayateSingle (Plain mainX keyX fusedY prefixY keyY sole)
open HayateLocations (Version)
open HayateLookupSources (rotationPlan switchingPlan)
open HayateMultiplicity (Provided)
open HayatePayload (Stream)
open HayatePackedReader (gate sums extract)
open HayatePackedCertificates (blind key)

variable {a : Setup} {log : Log}

namespace Single

def part (p : Pool (Tuple r)) (v : Plain r d n t) :
    Part p d (HayateZero.Result n) (List.replicate (n+2) false) :=
  Part.zero p (HayateHadamard.shape t) v.proof (fun i => v.data.tables (sole i)) v.values

theorem plain {p : Pool (Tuple r)} {v : Plain r d n t} {x : HayateZero.Result n} {u : Tuple r}
    (h : (part p v).holds x u) : v.data.valid u :=
  HayateSingle.plain (bs := []) (a := v) (p := p) (x := x) (u := u) h

structure Fused (g : ℕ) where
  product : Plain 162 18 17 16
  gate : FusedGate 162
  backend : Backend 162 18 g 17 20 mainX (HayateStack.roundOuter 0)

structure Prefixed (g : ℕ) where
  product : Plain 156 18 17 16
  gate : Prefix 156 1 0
  backend : Backend 156 18 g 17 20 mainX (HayateStack.roundOuter 0)

structure Switching (g : ℕ) where
  input : Source 39 11 (Track.full 8).vars
  product : Plain 39 11 7 13
  extract : Product 39 11 7
  backend : Backend 39 11 g 12 10 keyX (HayateStack.switching 0)

abbrev FusedResult := Result mainX fusedY 17 20
abbrev PrefixResult := Result mainX prefixY 17 20
abbrev KeyResult := Result keyX keyY 12 10

def Fused.role (v : Fused g) :
    Role 162 18 g 17 20 mainX fusedY HayateSingle.mainEarly HayateSingle.fusedLate :=
  ⟨fun p => part p v.product,v.backend.registry,fun p _ _ =>
    (Part.equality p accTrack v.gate.residual).thenDo fun _ => Part.product p v.gate.mono⟩

def Prefixed.role (v : Prefixed g) :
    Role 156 18 g 17 20 mainX prefixY HayateSingle.mainEarly HayateSingle.prefixLate :=
  ⟨fun p => part p v.product,v.backend.registry,fun p _ _ =>
    (Part.product p v.gate.mono).thenDo fun _ =>
      Part.equality p (fun _ : Fin 1 => Track.full 8) v.gate.finalSum⟩

def Switching.role (v : Switching g) :
    Role 39 11 g 12 10 keyX keyY HayateSingle.keyEarly HayateSingle.keyLate :=
  ⟨fun p => (Part.equality p (fun _ : Unit => Track.full 8) (fun _ => v.input)).thenDo
    (fun _ => part p v.product),v.backend.registry,fun p _ _ => Part.product p v.extract⟩

end Single
end Circuit

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
