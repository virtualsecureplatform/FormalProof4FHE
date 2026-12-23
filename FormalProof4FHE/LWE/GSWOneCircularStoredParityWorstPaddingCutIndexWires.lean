import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutIndexRows

/-! # Projection is uniform and uses only low input wires -/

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

variable {ℓ : ℕ}
local notation "ww" => ((width k - cutoff k)+(width k - cutoff k))
local notation "R" => ZMod (modulus ℓ)
local notation "M" => (count ℓ + count ℓ)
local notation "Big" => BatchTranscript R N M
local notation "Pads" => Masks (modulus ℓ) N M
local notation "Err" => Fin M → R
local notation "Places" => Edge k ↪ Fin M

def cross_unlabelled (hk : ww ≤ width ℓ) (slot : Edge k → Fin M) (X : Big) : System k :=
  fun t ↦ cross_sampleEq k hk X (slot t)

theorem cross_trim_bit (hk : ww ≤ width ℓ) (x : R) (a : Fin ww) :
    (word ww (cross_trim k hk x)).getLsbD a.val = (word (width ℓ) x).getLsbD a.val := by
  have ha := lt_of_lt_of_le a.isLt hk
  have he : cross_trim k hk x = (↑x.val : T) :=
    (congrArg (cross_trim k hk) (ZMod.natCast_zmod_val x)).symm.trans (map_natCast _ _)
  simp only [word,BitVec.getLsbD_ofNat,decide_eq_true a.isLt,decide_eq_true ha,Bool.true_and]
  rw [he,ZMod.val_natCast,show D*D = 2^ww by rw [pow_add]; rfl,Nat.testBit_mod_two_pow,
    decide_eq_true a.isLt,Bool.true_and]

theorem cross_unlabelled_gates (hk : ww ≤ width ℓ) (slot : Edge k → Fin M) :
    Builds (batch (modulus ℓ) N M (width ℓ)) (pull (cross_unlabelled k hk slot) (systemWires k)) 0 := by
  apply Builds.wires
  rintro _ ⟨_,h,rfl⟩
  rcases h with h|h
  · obtain ⟨j,h⟩ := Set.mem_iUnion.mp h
    obtain ⟨i,a,rfl⟩ := Set.mem_iUnion.mp h
    exact ⟨(some i,slot j,⟨a.val,lt_of_lt_of_le a.isLt hk⟩),
      funext fun X ↦ (cross_trim_bit k hk (X.1 i (slot j)) a).symm⟩
  obtain ⟨j,a,rfl⟩ := Set.mem_iUnion.mp h
  exact ⟨(none,slot j,⟨a.val,lt_of_lt_of_le a.isLt hk⟩),
    funext fun X ↦ (cross_trim_bit k hk (X.2 (slot j)) a).symm⟩

def cross_selectedSystem (hk : ww ≤ width ℓ) (r : Places) : Big →+ System k where
  toFun := cross_unlabelled k hk r
  map_zero' := by
    funext j
    refine Prod.ext ?_ ?_
    · funext i; exact map_zero (cross_trim k hk)
    exact map_zero (cross_trim k hk)
  map_add' X Y₁ := by
    funext j
    refine Prod.ext ?_ ?_
    · funext i; exact map_add (cross_trim k hk) _ _
    exact map_add (cross_trim k hk) _ _

theorem cross_selected_system_onto (hk : ww ≤ width ℓ) (r : Places) :
    Function.Surjective (cross_selectedSystem k hk r) := by
  intro X
  obtain ⟨A,hA⟩ := cross_selected_onto k hk r (fun j ↦ (X j).1)
  let z := fun j ↦ ((X j).2.val : R)
  refine ⟨(A,Function.extend r z 0),?_⟩
  funext j
  refine Prod.ext (congrFun hA j) ?_
  change cross_trim k hk (Function.extend r z 0 (r j)) = _
  rw [r.injective.extend_apply]
  simp only [z,map_natCast,ZMod.natCast_zmod_val]

theorem cross_selected_system_uniform (hk : ww ≤ width ℓ) (r : Places) (F : System k → ℝ) :
    (𝔼 X : Big, F (cross_unlabelled k hk r X)) = 𝔼 A, F A := by
  let f := cross_selectedSystem k hk r
  have h (A : System k) : (𝔼 C, F (f C)) = 𝔼 C, F (@Add.add (System k) _ (f C) A) := by
    obtain ⟨E,rfl⟩ := cross_selected_system_onto k hk r A
    symm
    apply Fintype.expect_equiv (Equiv.addRight E)
    intro C
    exact congrArg F (map_add f C E).symm
  calc
    _ = 𝔼 A : System k, 𝔼 C, F (@Add.add (System k) _ (f C) A) := by
      simp_rw [← h]
      rw [Finset.expect_const Finset.univ_nonempty]
      rfl
    _ = _ := by
      rw [Finset.expect_comm]
      have ht (C : Big) : (𝔼 A, F (@Add.add (System k) _ (f C) A)) = 𝔼 A, F A :=
        Fintype.expect_equiv (Equiv.addLeft (f C)) _ _ (fun _ ↦ rfl)
      simp_rw [ht]
      rw [Finset.expect_const Finset.univ_nonempty]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
