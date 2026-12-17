import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAffinePlan

/-! # Compiling adaptive high mask and body additions -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}



open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)


local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k


open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)


open Disclosure.Selective.Counts (ticket_embed share share_lower)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (eventually_small scaled)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "BoxVec" => Fin (Fintype.card (Edge k)) → T

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {q : ℕ} [NeZero q]

variable {u : ℕ} [NeZero u]
local notation "PairMasks" => ShortMasks k u × ShortMasks k D
local notation "PairRows" => ShortRows k u × ShortRows k D

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
local notation "bitsOf" => Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires

def PlanSize (l r a : ℕ) (P : LowPlan k u) : Prop :=
  (∀ j i, Has (quotientWires k u l) r (fun X ↦ (P X j).1 i) a) ∧
  (∀ j, Has (quotientWires k u l) r (fun X ↦ (P X j).2) a)

noncomputable def planBudget (K : Polynomial ℕ) :=
  let r : Polynomial ℕ := 2*(Polynomial.X+1)
  size*size*(size+1)*(K + r*(4*r+2))

private theorem collectPlan {α : Type} {S : Signals α} {a : ℕ} (U : Edge k → Signals α)
    (h : ∀ j, Builds S (U j) a) :
    Builds S (⋃ j, U j) (E₀*a) := by
  let e := (Fintype.equivFin (Edge k)).symm
  have hu : (⋃ i, U (e i)) = ⋃ j, U j := by
    ext z
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i,h⟩ ↦ ⟨e i,h⟩,fun ⟨j,h⟩ ↦ ⟨e.symm j,by simpa using h⟩⟩
  rw [← hu]
  exact gather _ (fun i ↦ h (e i))


omit [NeZero u] in
theorem change_gates (l r : ℕ) (hr : D = 2^r) (a : ℕ) (P : LowPlan k u)
    (hp : PlanSize k l r a P) :
    Builds (carryWires k u l r) (pull (changeUpper k P) (carryWires k u l r))
      (E₀*(N*(a+adder r))+E₀*(a+adder r)) := by
  let S := carryWires k u l r
  have liftLow (f : ShortRows k u → Z) (hf : Has (quotientWires k u l) r f a) :
      Has S r (fun X ↦ f X.1) a := by
    have he : Builds S (pull Prod.fst (quotientWires k u l)) 0 :=
      .wires (fun _ h ↦ Or.inl h)
    simpa only [pull,Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires,← Set.range_comp,Function.comp_def,zero_add]
      using! he.series (hf.subst Prod.fst)
  have hm (j : Edge k) (i : Fin N) :
      Has S r (fun X ↦ ((changeUpper k P X).2 j).1 i) (a+adder r) := by
    have ht : Has S r (fun X ↦ (X.2 j).1 i) 0 := by
      apply Builds.wires
      rintro _ ⟨d,rfl⟩
      exact Or.inr ⟨_,Or.inl (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨i,d,rfl⟩⟩),rfl⟩
    simpa only [zero_add] using! plus hr ht (liftLow _ (hp.1 j i))
  have hb (j : Edge k) :
      Has S r (fun X ↦ ((changeUpper k P X).2 j).2) (a+adder r) := by
    have ht : Has S r (fun X ↦ (X.2 j).2) 0 := by
      apply Builds.wires
      rintro _ ⟨d,rfl⟩
      exact Or.inr ⟨_,Or.inr (Set.mem_iUnion.mpr ⟨j,d,rfl⟩),rfl⟩
    simpa only [zero_add] using! plus hr ht (liftLow _ (hp.2 j))
  have high := (collectPlan k _ (fun j ↦ gather _ (hm j))).parallel (collectPlan k _ hb)
  have low : Builds S (pull Prod.fst (quotientWires k u l)) 0 :=
    .wires (fun _ h ↦ Or.inl h)
  simpa only [S,carryWires,quotientWires,pull,Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires,Set.image_union,Set.image_iUnion,
    ← Set.range_comp,Function.comp_def,changeUpper,zero_add] using! low.parallel high

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
