import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixSolver

/-! # Reducing the modulus of the full fresh batch -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Fragile (grid prime removed pairs mass altered)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "key" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable (s : Secret k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)

local notation "R" => ZMod (modulus k)
local notation "W" => GSWOneCircular.weight k
local notation "L" => GSWOneCircular.cutoff k


local notation "D" => radixSize k
local notation "S" => ZMod (radixSize k)
local notation "gwt" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "gshape" => shape (native k) N (publicSamples k)
open GSWBinaryRandomization (monomialValue)

local notation "φ" => GSWBinaryRandomization.signal gshape gwt (binaryEmbed s)
local notation "A₀" => Matrix (Fin N) (Fin M) S
local notation "b₀" => Fin M → S

local notation "I" => Option (Fin N)
local notation "E" => ProbComp.sampleIID M (fresh k)

local notation "SmallBatch" => BatchTranscript S N M

local notation "w" => (width k - L)
local notation "read" => unpack (native k) (publicSamples k)

open Correction.Affine.Rigidity.Public.Rows (rows index Coords available)
open Correction.Affine.Rigidity.Public.Rows.Projection
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
open LeftoverHash
local notation "r" => rows k
local notation "d₀" => depth k


local notation "V₀" => (Fin d₀ → S)
local notation "B₀" => Matrix (Fin N) (Fin d₀) S



def packLow (H : LowSeed k) (A : B₀) (b : V₀) : LowColumns k :=
  Sum.elim (fun _ ↦ b) (Sum.elim (fun i ↦ A i) H)

def projectLow (H : LowSeed k) (X : SmallBatch) : LowColumns k :=
  let l := compress (index k) H
  packLow k H (compressRows l X.1) (l X.2)

def lowProjected : ProbComp (LowColumns k) := do
  let H ← $ᵗ LowSeed k
  let a ← $ᵗ Secret k
  let X ← smallKey k a
  return projectLow k H X

def combineLow : LowSeed k × ((B₀) × V₀) ≃ LowColumns k where
  toFun x := packLow k x.1 x.2.1 x.2.2
  invFun f := (fun j ↦ f (.inr (.inr j)), Matrix.of fun i ↦ f (.inr (.inl i)), f (.inl ()))
  left_inv _ := rfl
  right_inv f := by
    funext i
    rcases i with _|(_|_) <;> rfl

variable (K : LowColumns k → ProbComp Bool)

theorem random_low :
    evalDist (do
      let H ← $ᵗ LowSeed k
      let A ← $ᵗ (B₀)
      let b ← $ᵗ (V₀)
      K (packLow k H A b)) = evalDist (($ᵗ LowColumns k) >>= K) := by
  rw [← evalDist_bind_bijective_uniform_cross (combineLow k) (combineLow k).bijective K,
    evalDist_bind ($ᵗ (LowSeed k × ((B₀) × V₀))),
    ← FiniteProduct.evalDist_independent_uniform_product,← evalDist_bind]
  simp only [bind_assoc,pure_bind]
  refine evalDist_bind_congr' _ fun H ↦ ?_
  rw [evalDist_bind ($ᵗ ((B₀) × V₀)),
    ← FiniteProduct.evalDist_independent_uniform_product,← evalDist_bind]
  simp only [bind_assoc,pure_bind]
  rfl

variable (H : LowSeed k)
local notation "ℓ" => compress (index k) H

def lowPost (x : (A₀) × V₀) : ProbComp Bool := do
  let e ← E
  K (packLow k H (compressRows ℓ x.1) (x.2 + ℓ (downWord k ∘ e)))

theorem ideal_low (hh : Tensor.Difference.coversAll H) :
    evalDist (LeftoverHash.ideal >>= lowPost k K H) =
      evalDist (do
        let A ← $ᵗ (B₀)
        let b ← $ᵗ (V₀)
        K (packLow k H A b)) := by
  rw [evalDist_bind,SeededProductTV.evalDist_ideal_eq_joint,← evalDist_bind]
  simp only [SeededProductTV.joint,bind_assoc,pure_bind,lowPost]
  refine Eq.trans ?_ (push _ (onto_rows ℓ (onto _ H hh))
    (fun A ↦ ($ᵗ (V₀)) >>= fun b ↦ K (packLow k H A b)))
  refine evalDist_bind_congr' _ fun A ↦ ?_
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero E (by simp)]
  refine evalDist_bind_congr' _ fun e ↦ ?_
  exact evalDist_bind_bijective_uniform_cross (Equiv.addRight (ℓ (downWord k ∘ e)))
    (Equiv.addRight _).bijective (fun b ↦ K (packLow k H (compressRows ℓ A) b))

theorem hashed_low :
    evalDist (do
      let a ← $ᵗ Secret k
      let X ← smallKey k a
      K (projectLow k H X)) =
      evalDist (hashed (Sketch.hash ℓ (reducedSignal k)) >>= lowPost k K H) := by
  simp only [smallKey,hashed,bind_assoc,pure_bind,lowPost]
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun A ↦ evalDist_bind_congr' _ fun a ↦
    evalDist_bind_congr' _ fun e ↦ ?_
  simp only [projectLow,Sketch.hash,map_add]

theorem low_conditional (hh : Tensor.Difference.coversAll H) :
    (do
      let a ← $ᵗ Secret k
      let X ← smallKey k a
      K (projectLow k H X)).boolDistAdvantage
      (do
        let A ← $ᵗ (B₀)
        let b ← $ᵗ (V₀)
        K (packLow k H A b)) ≤ Real.sqrt ((D:ℝ)^d₀ / 2^N) / 2 := by
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (hashed_low k K H),
    ← probOutput_congr (rfl : true = true) (ideal_low k K H hh)]
  refine (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    ((tvDist_bind_right_le _ _ _).trans ?_)
  simpa only [Vec,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow] using
    Sketch.distance ℓ (reducedSignal k) (onto _ H hh)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
