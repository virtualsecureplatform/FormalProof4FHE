import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingJointBinary

/-! # A polynomial gate bound for simultaneous binary reconstruction -/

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

noncomputable def jointCost (P J L : Polynomial ℕ) :=
  let c := size*size
  let r := L*c
  let a := jointBase P J
  let u := (0+r*(0+0+1+1)+1) + (0+c*(0+0+1+1)+1) + 1
  let v := 0+r*(c*(0+0+1+1)+0+1+1)+1
  let z := c*r*(0+(v+u+1)+1)
  let f := r*c*a+r*c*z
  let g := r*(f+a+1+1)
  g+c*((0+g+1)+0+1+1)+1

theorem joint_cost (P J L : Polynomial ℕ) (hm : m ≤ L.eval k) :
    Eigen.solveCost (Fintype.card (Fin m × Edge k)) E₀ ((jointBase P J).eval k) ≤
      (jointCost P J L).eval k := by
  have he : E₀ ≤ N*N := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      (Fintype.card_le_of_injective (Subtype.val : Edge k → Fin N × Fin N) Subtype.val_injective)
  have ht : (jointCost P J L).eval k =
      Eigen.solveCost (L.eval k * (N*N)) (N*N) ((jointBase P J).eval k) := by
    simp only [jointCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_zero,
      Polynomial.eval_one,size_eq,Eigen.solveCost,Eigen.invCost,Eigen.repairCost]
  rw [Fintype.card_prod,Fintype.card_fin,ht]
  exact Eigen.solve_mono (Nat.mul_le_mul hm he) he le_rfl

theorem recovered_ready (hk : 1 ≤ k) (H : Builder k) (C : Stack k m) (P J L : Polynomial ℕ)
    (hm : m ≤ L.eval k) (h : built k H (P.eval k)) (hc : stackReady k C (J.eval k))
    (d : ParityLabels k) :
    parityReady k hk (recoveredProposal k hk H C d) ((jointCost P J L).eval k) := by
  obtain ⟨ha,hb,hv⟩ := joint_ready k hk H C P J h hc
  obtain ⟨hu,ht⟩ := Eigen.solve_build ha hb hv d
  simp only [parityReady,recoveredProposal,reconstruct,parity_lift]
  exact ⟨fun j i ↦ Builds.budget (hu j i) (joint_cost k P J L hm),
    fun j ↦ Builds.budget (ht j) (joint_cost k P J L hm)⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
