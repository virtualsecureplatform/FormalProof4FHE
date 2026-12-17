import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRangeSecurity

/-! # Gates for offsets computed from a full transcript -/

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


local notation "High" => ShortMasks k D
local notation "Rows" => ShortRows k D
local notation "Vec" => Fin m → Z

local notation "Delta" => Edge k → Z
local notation "Input" => Secret k → (Tr) → ℝ
local notation "Bin" => ZMod 2
local notation "Word" => Fin N → Bin
local notation "Mat" => Matrix (Fin N) (Fin m) (ZMod 2)
namespace Blur



open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

private theorem collectRows {α : Type} {S : Signals α} {a : ℕ} (U : Edge k → Signals α)
    (h : ∀ j, Builds S (U j) a) :
    Builds S (⋃ j, U j) (E₀*a) := by
  let e := (Fintype.equivFin (Edge k)).symm
  have hu : (⋃ i, U (e i)) = ⋃ j, U j := by
    ext z
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i,h⟩ ↦ ⟨e i,h⟩,fun ⟨j,h⟩ ↦ ⟨e.symm j,by simpa using h⟩⟩
  rw [← hu]
  exact gather _ (fun i ↦ h (e i))



noncomputable def proposed (a : Layout k n) (p : (Tr) → Prediction.Bits n) (X : Tr) :=
  move k a (-boolShift k (p X)) X

theorem proposed_gates (hk : 1 ≤ k) (a : Layout k n) (p : (Tr) → Prediction.Bits n)
    (K : Polynomial ℕ) (hp : ∀ j, Builds (Src) {fun X ↦ p X j} (K.eval k)) :
    Builds (Src) (pull (proposed k a p) (Src))
      ((planBudget (2*(Polynomial.X+1)*(K+1))).eval k) := by
  let S := Src
  let r := upperLength k
  let b := r*(K.eval k+1)
  have hr : D = 2^r := by
    unfold Disclosure.Selective.Counts.radixSize
    rw [Disclosure.Selective.Counts.high_width k hk]
    rfl
  have hd (j : Edge k) (i : Fin N) :
      Has S r (fun X ↦ displacement k a (-boolShift k (p X)) j i) b := by
    by_cases hj : insidePair k a.U j
    · by_cases hi : i = j.val.1
      · subst i
        let l := a.slot ⟨j.val.2,hj.2⟩
        have hc : Has S r (fun _ ↦ (-1 : Z)) 0 :=
          Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.constant _
        have hn (x : Bool) : -(if x then (1 : Z) else 0) = if x then -1 else 0 := by
          cases x <;> simp
        simpa [displacement,hj,boolShift,b,l,hn] using!
          IntervalCover.Circuit.Gates.Validation.select (hp l) hc
      simpa [displacement,hj,Pi.single_eq_of_ne hi] using!
        (show Has S r (fun _ ↦ (0 : Z)) b from
          (Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.constant _).budget (Nat.zero_le _))
    simpa [displacement,hj] using!
      (show Has S r (fun _ ↦ (0 : Z)) b from
        (Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.constant _).budget (Nat.zero_le _))
  have hm (j : Edge k) (i : Fin N) :
      Has S r (fun X ↦ ((proposed k a p X).2 j).1 i) (b+adder r) := by
    have ht : Has S r (fun X ↦ (X.2 j).1 i) 0 := by
      apply Builds.wires
      rintro _ ⟨d,rfl⟩
      exact Or.inr ⟨_,Or.inl (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨i,d,rfl⟩⟩),rfl⟩
    simpa only [zero_add,proposed,move,Pi.add_apply] using! plus hr ht (hd j i)

  have hb (j : Edge k) : Has S r (fun X ↦ (X.2 j).2) (b+adder r) := by
    apply (Builds.wires _).budget (Nat.zero_le _)
    rintro _ ⟨d,rfl⟩
    exact Or.inr ⟨_,Or.inr (Set.mem_iUnion.mpr ⟨j,d,rfl⟩),rfl⟩
  have high := (collectRows k _ (fun j ↦ gather _ (hm j))).parallel (collectRows k _ hb)
  have low : Builds S (pull Prod.fst (quotientWires k (carryMod k) (lowLength k))) 0 :=
    .wires (fun _ h ↦ Or.inl h)
  refine Builds.budget (m := E₀*(N*(b+adder r))+E₀*(b+adder r)) ?_ ?_
  · simpa only [S,carryWires,quotientWires,pull,Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires,Set.image_union,Set.image_iUnion,
      ← Set.range_comp,Function.comp_def,proposed,move,zero_add] using! low.parallel high
  have hl : E₀ ≤ N*N := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      (Fintype.card_le_of_injective (Subtype.val : Edge k → Fin N × Fin N) Subtype.val_injective)
  simp only [b,r,planBudget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_X,Polynomial.eval_ofNat,size_eq,adder,upperLength]
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hl))
  exact le_of_eq (by ring)

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
