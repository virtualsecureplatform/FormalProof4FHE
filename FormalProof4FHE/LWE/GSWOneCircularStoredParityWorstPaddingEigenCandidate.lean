import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingEigenListGates

/-! # Listing every parity match from adaptive affine coefficients -/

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

def parityMatch (hk : 1 ≤ k) (s : Secret k) (U : HighMasks k) (v : Labels k) :=
  ∀ j, parityHom k hk (v j) = parityHom k hk (graphValue k s U j)

theorem parity_list (hk : 1 ≤ k) (U : HighMasks k) (v : Labels k) (s : Secret k)
    (h : parityMatch k hk s U v) : ∃ j, graphList k hk U v j = s := by
  have hr (j : Edge k) : pairRow k hk U v j = pairRow k hk U (graphValue k s U) j := by
    funext l
    cases l
    · exact h j
    rfl
  have hm (i : Fin N) : productMatrix k hk U v i = productMatrix k hk U (graphValue k s U) i := by
    ext t l
    cases t <;> simp [productMatrix,hr]
  obtain ⟨j,hj⟩ := graph_list_complete k hk U _ s rfl
  exact ⟨j,by simpa only [graphList,hm] using hj⟩

abbrev Proposal := Batch k → HighMasks k × Labels k

def parityReady (hk : 1 ≤ k) (H : Proposal k) (a : ℕ) :=
  (∀ j i, Eigen.Bit raw (fun X ↦ parityHom k hk ((H X).1 j i)) a) ∧
  (∀ j, Eigen.Bit raw (fun X ↦ parityHom k hk ((H X).2 j)) a)

theorem product_gates (hk : 1 ≤ k) (H : Proposal k) (a : ℕ) (hh : parityReady k hk H a)
    (i : Fin N) (t l : Ix) :
    Eigen.Bit raw (fun X ↦ productMatrix k hk (H X).1 (H X).2 i t l) a := by
  have hp : Eigen.Bit raw (fun _ ↦ pointRow k i l) a :=
    Builds.budget (Eigen.bit_const _ _) (Nat.zero_le _)
  have hr (j : Edge k) : Eigen.Bit raw (fun X ↦ pairRow k hk (H X).1 (H X).2 j l) a := by
    cases l with
    | none => exact hh.2 j
    | some r =>
      have hn : ∀ u : K₂, -u = u := by decide
      simp only [pairRow,hn]
      exact hh.1 j r
  cases t with
  | none => exact hp
  | some r =>
    by_cases h : i < r
    · simpa only [productMatrix,Matrix.of_apply,dite_eq_left h] using hr ⟨(i,r),h⟩
    by_cases he : r < i
    · simpa only [productMatrix,Matrix.of_apply,dite_eq_right h,dite_eq_left he] using hr ⟨(r,i),he⟩
    simpa only [productMatrix,Matrix.of_apply,dite_eq_right h,dite_eq_right he] using hp

noncomputable def eigenCost (P : Polynomial ℕ) :=
  let n := size+1
  let c := n*2+(n*2+1)+2 + (n*(n*2+1+1+1)+1)
  let u := n*(1+1)+1
  let a := n*n*(2*(n*n)*c) + (n*n*(u+1+(u+1)+1) + u)
  size*(n*n)*P + size*a

noncomputable def candidate (hk : 1 ≤ k) (H : Proposal k) (j : Ix) (X : Batch k) :=
  graphList k hk (H X).1 (H X).2 j

theorem candidate_gates (hk : 1 ≤ k) (H : Proposal k) (P : Polynomial ℕ)
    (hh : parityReady k hk H (P.eval k)) (j : Ix) :
    efficient k (candidate k hk H j) ((eigenCost P).eval k) := by
  intro o
  let A := fun X : Batch k ↦ productMatrix k hk (H X).1 (H X).2
  let f := fun t : Fin N × (Ix × Ix) ↦ fun X ↦ Eigen.flag (A X t.1 t.2.1 t.2.2)
  have ha : ∀ i, Eigen.MatrixReady (raw ∪ Set.range f) (fun X ↦ A X i) := by
    intro i t l
    exact Builds.wires (Set.singleton_subset_iff.mpr (Or.inr ⟨(i,t,l),rfl⟩))
  have he := Eigen.save_bank (f := f) (a := P.eval k)
    (fun t ↦ product_gates k hk H _ hh t.1 t.2.1 t.2.2) (Eigen.enumerate_build A j o ha)
  simp only [Fintype.card_prod,Fintype.card_option,Fintype.card_fin] at he
  simp only [eigenCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_ofNat,size_eq]
  exact he

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
