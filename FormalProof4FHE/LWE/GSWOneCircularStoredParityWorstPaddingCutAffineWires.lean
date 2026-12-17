import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAffineDigits

/-! # The low and carry digits use only input wires -/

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

local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)

omit [NeZero q] [NeZero u] in
theorem bare_gates (l r : ℕ) (h : q ∣ D*D) (hl : u = 2^l) (hr : D = 2^r)
    (hq : q = u*D) (hw : l+r ≤ ww) :
    Builds (systemWires k) (pull (divideRows k u ∘ reduceRows k h) (carryWires k u l r)) 0 := by
  have hp : q = 2^(l+r) := by rw [pow_add,← hl,← hr,hq]
  have hv (x : T) : (ZMod.castHom h (ZMod q) x).val = x.val % 2^(l+r) := by
    conv_lhs => arg 1; arg 2; rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast,ZMod.val_natCast,← hp]
  have lowBit (x : T) (i : Fin l) :
      (word ww x).getLsbD i.val =
      (word l ((ZMod.castHom h (ZMod q) x).val : ZMod u)).getLsbD i.val := by
    have ht : i.val < ww := by omega
    have ha : i.val < l+r := by omega
    simp only [word,BitVec.getLsbD_ofNat,decide_eq_true i.isLt,decide_eq_true ht,
      Bool.true_and,ZMod.val_natCast,hv,hl,Nat.testBit_mod_two_pow,decide_eq_true ha]
  have highBit (x : T) (i : Fin r) :
      (word ww x).getLsbD (i.val+l) =
      (word r (((ZMod.castHom h (ZMod q) x).val / u : ℕ) : Z)).getLsbD i.val := by
    have ht : i.val+l < ww := by omega
    have ha : i.val+l < l+r := by omega
    simp only [word,BitVec.getLsbD_ofNat,decide_eq_true i.isLt,decide_eq_true ht,
      Bool.true_and,ZMod.val_natCast,hv,hl,hr,Nat.testBit_mod_two_pow,
      Nat.testBit_div_two_pow,decide_eq_true ha]
  apply Builds.wires
  rintro _ ⟨f,hf,rfl⟩
  rcases hf with ⟨_,hm|hb,rfl⟩|⟨_,hm|hb,rfl⟩
  · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hm
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hj
    obtain ⟨a,rfl⟩ := hi
    left
    refine Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨i,⟨a.val,by omega⟩,?_⟩⟩
    funext X
    exact lowBit ((X j).1 i) a
  · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hb
    obtain ⟨a,rfl⟩ := hj
    right
    refine Set.mem_iUnion.mpr ⟨j,⟨a.val,by omega⟩,?_⟩
    funext X
    exact lowBit ((X j).2) a
  · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hm
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hj
    obtain ⟨a,rfl⟩ := hi
    left
    refine Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨i,⟨a.val+l,by omega⟩,?_⟩⟩
    funext X
    exact highBit ((X j).1 i) a
  · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hb
    obtain ⟨a,rfl⟩ := hj
    right
    refine Set.mem_iUnion.mpr ⟨j,⟨a.val+l,by omega⟩,?_⟩
    funext X
    exact highBit ((X j).2) a

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
