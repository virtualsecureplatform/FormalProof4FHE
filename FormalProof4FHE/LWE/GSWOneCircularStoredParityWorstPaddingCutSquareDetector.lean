import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSquareGates

/-! # Testing the common equation with a selected corner fixed -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {k : ℕ}
local notation "N" => dimension k
open Disclosure.Selective.Counts (radixSize)
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "r₀" => publicSamples k
local notation "Tbl" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "mag" => LatticeCrypto.centeredRepr
open TFHE.NoiseBounds
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Rectangle

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (count l)
local notation "Room" => LayoutFit k l (publicSamples k)
local notation "Err" => Fin (count l) → R
local notation "TrialRow" => Batch l → Equation k
local notation "E₀" => Fintype.card (Edge k)


local notation "Family" => T → Trial k l
local notation "Offset" => Secret l → Batch l → T
local notation "starts" m:arg q:arg => Fin (m*q) → T
local notation "wReal" => ((w:ℕ):ℝ)


local notation "Active" => {j : Edge k // live k l j}
local notation "Vec" => Fin (dimension l) → T
local notation "Plans" => (Fin (dimension l) → T) → Trial k l
open Rounded
open Rounded.Adaptive (left right)

local notation "d" => sideDim l
local notation "Side" => Option (Fin (sideDim l))
local notation "Place" => Option (Fin (sideDim l)) ⊕ Option (Fin (sideDim l))
local notation "SideKey" => Option (Fin (sideDim l)) → Bool
local notation "SubKey" => Fin (sideDim l) → Bool
local notation "BlockRows" => Option (Fin (sideDim l)) → Fin (count l) → R
local notation "SubRows" => Matrix (Fin (sideDim l)) (Fin (count l)) R
local notation "Packet" => (BlockRows) × (Err)
local notation "Sub" => BatchTranscript R (sideDim l) (count l)
local notation "pins" => batch (modulus l) (sideDim l) (count l) (width l)
local notation "thin" => ProbComp.sampleIID (count l) (narrow l)

local notation "Arm" => (SideKey) × (Packet)
local notation "Witness" => (SubKey) × (Err)
variable {i : {j : Edge k // live k l j}}

variable (h : LayoutFit k l (publicSamples k)) (L : Layout k i)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
local notation "bits" => width l

def mergeCost {α : Type} [CommSemiring α] (m z : α) :=
  let v := blockCost m z
  v+v+Gates.addPrice z+0+Gates.addPrice z

theorem merge_gate (u : Err) {X Y : Sub → (Arm)} (hx : ready X) (hy : ready Y) :
    BatchSize pins bits (fun Z₀ ↦ merge L u (X Z₀) (Y Z₀)) (mergeCost d bits) := by
  have eq : modulus l = 2^bits := by unfold modulus width; rfl
  constructor
  · intro p j
    have hv : blockCost d bits ≤ mergeCost d bits := by simp only [mergeCost]; omega
    obtain ⟨z,rfl⟩ := L.place.surjective p
    simp only [merge,Matrix.of_apply,joined]
    cases z with
    | inl a => exact (hx.1 a j).budget hv
    | inr a => exact (hy.1 a j).budget hv
  intro j
  exact plus eq (plus eq (hx.2 j) (hy.2 j)) (constant (u j))

noncomputable def price (J : Polynomial ℕ) :=
  let z := (Polynomial.X+1 : Polynomial ℕ)^2
  let v := 2*(Polynomial.X+1 : Polynomial ℕ)
  (size+1)*rowPolynomial*z*mergeCost size z + testCost size (v+v) J

theorem compile (hk : 1 ≤ k) (u : Err) {F : TrialRow} {J : Polynomial ℕ}
    (hf : Fast k F (J.eval k)) {X Y : Sub → (Arm)} (hx : ready X) (hy : ready Y)
    (s : Secret l) :
    Builds pins {fun Z₀ ↦ probe k h i s F (merge L u (X Z₀) (Y Z₀))} ((price J).eval k) := by
  have ht := (bundle (merge_gate L u hx hy)).series
    ((probe_gate k hk h i s hf).subst (fun Z₀ ↦ merge L u (X Z₀) (Y Z₀)))
  simp only [pull,Set.image_singleton] at ht
  apply ht.budget
  have hm := poly_mono rowPolynomial h.below
  rw [rowPolynomial_eval,rowPolynomial_eval] at hm
  have hd := h.cols
  have hu := h.below
  have hd' : sideDim l ≤ dimension k := by have := side_size l; omega
  rw [Disclosure.Selective.Counts.high_width k hk]
  simp only [price,mergeCost,blockCost,bodyCost,testCost,phaseCost,Cell.diffCost,Gates.addPrice,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,Polynomial.eval_zero,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_ofNat,size_eq,rowPolynomial_eval,width,scale]
  gcongr

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Rectangle

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
