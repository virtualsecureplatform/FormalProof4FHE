import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutUnitLinear

/-! # Compiling the public orientation of each corner -/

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

local notation "Tr" => ShortRows k (carryMod k) × ShortRows k D
local notation "Src" => carryWires k (carryMod k) (lowLength k) (upperLength k)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

noncomputable def cornerBudget (K : Polynomial ℕ) :=
  let r : Polynomial ℕ := 2*(Polynomial.X+1)
  size*size*(r*(K+0+1)+r*(4*r+2))

private theorem collectCorner {α : Type} {S : Signals α} {a : ℕ} (U : Edge k → Signals α)
    (h : ∀ j, Builds S (U j) a) :
    Builds S (⋃ j, U j) (E₀*a) := by
  let e := (Fintype.equivFin (Edge k)).symm
  have hu : (⋃ i, U (e i)) = ⋃ j, U j := by
    ext z
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i,h⟩ ↦ ⟨e i,h⟩,fun ⟨j,h⟩ ↦ ⟨e.symm j,by simpa using h⟩⟩
  rw [← hu]
  exact gather _ (fun i ↦ h (e i))



theorem corner_gates (hk : 1 ≤ k) (K : Polynomial ℕ)
    (σ : PublicPart k (carryMod k) → Edge k → Bool)
    (hs : ∀ j, Builds Src {fun X ↦ σ (publicPart k X) j} (K.eval k)) :
    Builds Src (pull (corner k σ) Src) ((cornerBudget K).eval k) := by
  have hr : D = 2^(upperLength k) := by
    unfold Disclosure.Selective.Counts.radixSize
    rw [Disclosure.Selective.Counts.high_width k hk]
    rfl
  have hm (j : Edge k) (i : Fin N) :
      Has Src (upperLength k) (fun X ↦ ((corner k σ X).2 j).1 i) 0 := by
    apply Builds.wires
    rintro _ ⟨d,rfl⟩
    exact Or.inr ⟨_,Or.inl (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨i,d,rfl⟩⟩),rfl⟩
  have hb (j : Edge k) :
      Has Src (upperLength k) (fun X ↦ ((corner k σ X).2 j).2)
        (upperLength k*(K.eval k+0+1)+adder (upperLength k)) := by
    have ht : Has Src (upperLength k) (fun X ↦ (X.2 j).2) 0 := by
      apply Builds.wires
      rintro _ ⟨d,rfl⟩
      exact Or.inr ⟨_,Or.inr (Set.mem_iUnion.mpr ⟨j,d,rfl⟩),rfl⟩
    simpa only [zero_add] using! plus hr ht
      (IntervalCover.Circuit.Gates.Validation.select (hs j) (constant (1:Z)))
  have high := (collectCorner k _ (fun j ↦ gather _ (hm j))).parallel (collectCorner k _ hb)
  have low : Builds Src (pull Prod.fst (quotientWires k (carryMod k) (lowLength k))) 0 :=
    .wires (fun _ h ↦ Or.inl h)
  have he : E₀ ≤ N*N := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      (Fintype.card_le_of_injective (Subtype.val : Edge k → Fin N × Fin N) Subtype.val_injective)
  refine Builds.budget ?_ (show E₀*(upperLength k*(K.eval k+0+1)+adder (upperLength k)) ≤ _ from ?_)
  · simpa only [carryWires,quotientWires,pull,Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires,
      Set.image_union,Set.image_iUnion,← Set.range_comp,Function.comp_def,corner,bumpBody,
      upperTranslate,zero_add,mul_zero] using! low.parallel high
  simp only [cornerBudget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_zero,Polynomial.eval_X,Polynomial.eval_ofNat,size_eq,adder,upperLength]
  exact Nat.mul_le_mul_right _ he

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
