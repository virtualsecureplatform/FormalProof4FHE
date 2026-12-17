import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutShortCarry

/-! # The two views feed the decoder by wiring alone -/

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
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
local notation "bitsOf" => Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires

def carryWires (u l r : ℕ) : Signals (ShortRows k u × ShortRows k D) :=
  pull Prod.fst (quotientWires k u l) ∪ pull Prod.snd (quotientWires k D r)

omit [NeZero q] in
theorem join_view_gates (l r : ℕ) (hl : u = 2^l) (hr : D = 2^r) (hq : q = u*D) :
    Builds (carryWires k u l r) (pull (joinView k q) (quotientWires k q (l+r))) 0 := by
  have hp : q = 2^(l+r) := by rw [pow_add,← hl,← hr,hq]
  have he (F : ShortRows k u → ZMod u) (G : ShortRows k D → Z)
      (hf : bitsOf l F ⊆ quotientWires k u l) (hg : bitsOf r G ⊆ quotientWires k D r)
      (a : Fin (l+r)) :
      (fun X : ShortRows k u × ShortRows k D ↦
        (word (l+r) (joinResidues k q (F X.1) (G X.2))).getLsbD a.val) ∈ carryWires k u l r := by
    have hv (x : ZMod u) (y : Z) :
        (word (l+r) (joinResidues k q x y)).getLsbD a.val =
          if a.val < l then x.val.testBit a.val else y.val.testBit (a.val-l) := by
      simp only [word,BitVec.getLsbD_ofNat,decide_eq_true a.isLt,Bool.true_and,
        joinResidues,← Nat.cast_mul,← Nat.cast_add,ZMod.val_natCast,hp,Nat.testBit_mod_two_pow]
      rw [Nat.add_comm,show u*y.val = 2^l*y.val by rw [hl],
        Nat.testBit_two_pow_mul_add _ (x.val_lt.trans_eq hl)]
    by_cases ha : a.val < l
    · left
      refine ⟨_,hf ⟨⟨a.val,ha⟩,rfl⟩,?_⟩
      funext X
      rw [hv,ite_eq_left ha]
      simp only [Function.comp_apply,word,BitVec.getLsbD_ofNat,
        decide_eq_true ha,Bool.true_and]
    right
    have ht : a.val-l < r := by omega
    refine ⟨_,hg ⟨⟨a.val-l,ht⟩,rfl⟩,?_⟩
    funext X
    rw [hv,ite_eq_right ha]
    simp only [Function.comp_apply,word,BitVec.getLsbD_ofNat,
      decide_eq_true ht,Bool.true_and]
  apply Builds.wires
  rintro _ ⟨f,hf,rfl⟩
  rcases hf with hm|hb
  · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hm
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hj
    obtain ⟨a,rfl⟩ := hi
    exact he (fun X ↦ (X j).1 i) (fun X ↦ (X j).1 i)
      (fun _ h ↦ Or.inl (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨i,h⟩⟩))
      (fun _ h ↦ Or.inl (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨i,h⟩⟩)) a
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hb
  obtain ⟨a,rfl⟩ := hj
  exact he (fun X ↦ (X j).2) (fun X ↦ (X j).2)
    (fun _ h ↦ Or.inr (Set.mem_iUnion.mpr ⟨j,h⟩))
    (fun _ h ↦ Or.inr (Set.mem_iUnion.mpr ⟨j,h⟩)) a

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
