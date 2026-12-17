import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingEigenList

/-! # Listing binary secrets satisfying the affine completion equation -/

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
local notation "Ix" => Option (Fin N)

def parityHom (hk : 1 ≤ k) : Z →+* K₂ :=
  ZMod.castHom (by
    rw [Disclosure.Selective.Counts.radix_size k hk]
    exact dvd_pow_self _ (by unfold scale; omega)) _

def augmented (s : Secret k) : Ix → K₂
  | none => 1
  | some i => binaryEmbed s i

def pointRow (i : Fin N) (l : Ix) : K₂ := if l = some i then 1 else 0

def pairRow (hk : 1 ≤ k) (U : HighMasks k) (v : Labels k) (j : Edge k) : Ix → K₂
  | none => parityHom k hk (v j)
  | some l => -parityHom k hk (U j l)

def productMatrix (hk : 1 ≤ k) (U : HighMasks k) (v : Labels k) (i : Fin N) :
    Matrix Ix Ix K₂ := Matrix.of fun t ↦
  match t with
  | none => pointRow k i
  | some j =>
    if h : i < j then pairRow k hk U v ⟨(i,j),h⟩
    else if h : j < i then pairRow k hk U v ⟨(j,i),h⟩ else pointRow k i

theorem parity_embed (hk : 1 ≤ k) (s : Secret k) (i : Fin N) :
    parityHom k hk (binaryEmbed s i) = binaryEmbed s i := by
  simp only [binaryEmbed]
  split <;> simp

theorem pair_row (hk : 1 ≤ k) (s : Secret k) (U : HighMasks k) (j : Edge k) :
    dotProduct (pairRow k hk U (graphValue k s U) j) (augmented k s) =
      (binaryEmbed s j.val.1 : K₂) * binaryEmbed s j.val.2 := by
  rw [dotProduct,Fintype.sum_option]
  simp only [pairRow,augmented,graphValue,map_add,productBit,map_mul,parity_embed,
    mul_one,neg_mul,Finset.sum_neg_distrib,add_assoc]
  have hd : parityHom k hk (dotProduct (binaryEmbed s) (U j)) =
      ∑ i, parityHom k hk (U j i) * binaryEmbed s i := by
    simp only [dotProduct,map_sum,map_mul,parity_embed]
    exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)
  rw [hd,add_neg_cancel,add_zero]

theorem product_eigen (hk : 1 ≤ k) (s : Secret k) (U : HighMasks k) (i : Fin N) :
    (productMatrix k hk U (graphValue k s U) i).mulVecLin (augmented k s) =
      if s i then augmented k s else 0 := by
  have hp : dotProduct (pointRow k i) (augmented k s) = binaryEmbed s i := by
    simp [pointRow,dotProduct,ite_mul,augmented]
  funext t
  rw [Matrix.mulVecLin_apply,Matrix.mulVec,ite_apply]
  cases t with
  | none => simp [productMatrix,hp,augmented,binaryEmbed]
  | some j =>
    simp only [productMatrix,Matrix.of_apply,augmented,Pi.zero_apply]
    split
    · rw [pair_row]
      cases h : s i <;> simp [binaryEmbed,h]
    split
    · rw [pair_row,mul_comm]
      cases h : s i <;> simp [binaryEmbed,h]
    have hij : i = j := by omega
    rw [hp,← hij]
    cases h : s i <;> simp [binaryEmbed,h]

noncomputable def graphList (hk : 1 ≤ k) (U : HighMasks k) (v : Labels k) (j : Ix) : Secret k :=
  Eigen.enumerate (fun i ↦ (productMatrix k hk U v i).mulVecLin) j

theorem graph_list_complete (hk : 1 ≤ k) (U : HighMasks k) (v : Labels k) (s : Secret k)
    (h : v = graphValue k s U) : ∃ j, graphList k hk U v j = s := by
  subst v
  apply Eigen.enumerate_correct _ (augmented k s) _ s (product_eigen k hk s U)
  intro hz
  exact one_ne_zero (show (1:K₂) = 0 from congrFun hz none)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
