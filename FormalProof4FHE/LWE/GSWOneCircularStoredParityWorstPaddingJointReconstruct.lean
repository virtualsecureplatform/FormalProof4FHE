import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingJointRows

/-! # Transforming the remaining binary ambiguity into an affine proposal -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

local notation "Y" => Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)

local notation "r₀" => publicSamples k
local notation "vec" => Recycle.Vec (modulus k) N
local notation "src" => Recycle.Table vec r₀
variable {m : ℕ}

open Disclosure.Selective.Counts (radixSize upWord up_product upMask reducedSignal up_norm
  radix_factor downWord down_up_low digitWeight digit_small up_gates)
open TFHE.NoiseBounds
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "B" => GSWOneCircular.weight k
local notation "w" => (width k - cutoff k)
local notation "lo" => Fin (GSWOneCircular.weight k)
local notation "low" => Fin (publicSamples k) → Fin (dimension k) → Fin (GSWOneCircular.weight k)
local notation "hi" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "auxB" => BatchTranscript Z N M


local notation "T" => ZMod (radixSize k * radixSize k)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "coef" => digitWeight k ∘ GSWMixedStoredView.weight (native k) N r₀
local notation "kind" => shape (native k) N r₀

local notation "Square" => Matrix (Fin N) (Fin N) T
local notation "VectorT" => Fin N → T
local notation "NoiseT" => Edge k → T

local notation "MatE" => Matrix (Edge k) (Edge k) T
local notation "MatA" => Matrix (Edge k) (Fin N) T
local notation "E₀" => Fintype.card (Edge k)

local notation "K₂" => ZMod 2
local notation "RowIx" => Fin m × Edge k
local notation "PC" => Matrix (Fin m × Edge k) (Edge k) K₂
local notation "PM" => Matrix (Fin m × Edge k) (Fin N) K₂
local notation "PB" => (Fin m × Edge k) → K₂

def bitLift (x : K₂) : Z := ↑x.val

theorem parity_lift (hk : 1 ≤ k) (x : K₂) : parityHom k hk (bitLift k x) = x := by
  rw [bitLift,map_natCast,ZMod.natCast_zmod_val]

noncomputable def reconstruct (A : PC) (G : PM) (v : PB) (d : ParityLabels k) :
    HighMasks k × Labels k :=
  (fun j i ↦ bitLift k ((Eigen.inverseFor A * G) j i),
    fun j ↦ bitLift k ((Eigen.inverseFor A *ᵥ v + Eigen.remainderMap A *ᵥ d) j))

theorem reconstruct_match (hk : 1 ≤ k) (s : Secret k) (A : PC) (G : PM) (v : PB)
    (d : ParityLabels k) (hv : v = A *ᵥ pairParity k hk s + G *ᵥ binaryEmbed s)
    (hd : Eigen.unresolved A (pairParity k hk s) = Eigen.unresolved A d) :
    parityMatch k hk s (reconstruct k A G v d).1 (reconstruct k A G v d).2 := by
  have he := Eigen.solve_affine A G _ _ _ _ hv hd
  intro j
  rw [graphValue,map_add,joint_affine]
  have hm : parityHom k hk ∘ (reconstruct k A G v d).1 j = (Eigen.inverseFor A * G) j := by
    funext i
    exact parity_lift k hk _
  rw [hm]
  exact (parity_lift k hk _).trans (congrFun he j)

abbrev Stack (m : ℕ) := Batch k → Fin m → Relations k

noncomputable def recoveredProposal (hk : 1 ≤ k) (H : Builder k)
    (C : Stack k m) (d : ParityLabels k) : Proposal k :=
  fun X ↦ reconstruct k (jointMatrix k hk (C X)) (jointMasks k hk (H X) (C X))
    (jointBodies k hk (H X) (C X)) d

def jointFits (hk : 1 ≤ k) (H : Builder k) (C : Stack k m) (b l : ℕ) (X : Batch k) :=
  (∀ t, marginFits k (H X) (C X t) b) ∧ Eigen.ambiguity (jointMatrix k hk (C X)) ≤ l

theorem recovered_match (hk : 1 ≤ k) (H : Builder k) (C : Stack k m)
    (b l : ℕ) (x : Secret k × Batch k)
    (hx : consistent k x.1 (H x.2) b) (hc : jointFits k hk H C b l x.2)
    (d : ParityLabels k)
    (hd : Eigen.unresolved (jointMatrix k hk (C x.2)) (pairParity k hk x.1) =
      Eigen.unresolved (jointMatrix k hk (C x.2)) d) :
    matchesParity k hk (recoveredProposal k hk H C d) x :=
  reconstruct_match k hk x.1 _ _ _ d
    (joint_equations k hk x.1 (H x.2) (C x.2) b hx hc.1) hd

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
