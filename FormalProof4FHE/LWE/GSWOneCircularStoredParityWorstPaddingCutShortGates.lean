import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutShortRisk

/-! # Zero extension of quotient rows has zero gate cost -/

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

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "bitsOf" => Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires

def quotientWires (q l : ℕ) : Signals (ShortRows k q) :=
  (⋃ (p : Edge k) (i : Fin N), bitsOf l (fun X : ShortRows k q ↦ (X p).1 i)) ∪
    ⋃ p : Edge k, bitsOf l (fun X : ShortRows k q ↦ (X p).2)

theorem extend_gates (l : ℕ) (hl : q = 2^l) (hq : q ≤ D*D) :
    Builds (quotientWires k q l) (pull (extendRows k) (systemWires k)) 0 := by
  let S := quotientWires k q l
  have he (F : ShortRows k q → ZMod q) (hF : bitsOf l F ⊆ S)
      (a : Fin ww) :
      (fun X ↦ (word ww ((F X).val : T)).getLsbD a.val) ∈ S ∪ {fun _ ↦ false} := by
    have hv (X) : ((F X).val : T).val = (F X).val := by
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt ((F X).val_lt.trans_le hq)]
    by_cases ha : a.val < l
    · left
      apply hF
      refine ⟨⟨a.val,ha⟩,?_⟩
      funext X
      simp only [word,BitVec.getLsbD_ofNat,decide_eq_true a.isLt,decide_eq_true ha,
        Bool.true_and,hv]
    right
    apply Set.mem_singleton_iff.mpr
    funext X
    have hh : (F X).val < 2^a.val :=
      (F X).val_lt.trans_le (hl.le.trans (Nat.pow_le_pow_right (by decide) (le_of_not_gt ha)))
    simp only [word,BitVec.getLsbD_ofNat,hv,Nat.testBit_lt_two_pow hh,Bool.and_false]
  have hs : Builds S (S ∪ {fun _ ↦ false}) 0 :=
    .parallel (.wires (Set.Subset.refl S)) (.constant S false)
  refine hs.series (n := 0) (.wires ?_)
  rintro _ ⟨f,hf,rfl⟩
  rcases hf with hm|hb
  · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hm
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hj
    obtain ⟨a,rfl⟩ := hi
    exact he (fun X ↦ (X j).1 i) (fun _ h ↦ Or.inl
      (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨i,h⟩⟩)) a
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hb
  obtain ⟨a,rfl⟩ := hj
  exact he (fun X ↦ (X j).2) (fun _ h ↦ Or.inr (Set.mem_iUnion.mpr ⟨j,h⟩)) a

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
