import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedMatched

/-! # Probability that the matched redraw returns the original secret -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash LatticeCrypto
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows (Mask narrowBox)
open TFHE.NoiseBounds
open scoped Classical
variable (k : ℕ)

local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "Rad" => wideRadius k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "V" => Fin N → R

open Sum (inl inr)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has BatchSize)
open IntervalCover.Circuit.Gates.Validation (residue residueCost)
open GSWQuadraticPreimageGSW
local notation "W" => width k
local notation "sig" => StoredParity.signal (native k) pub
local notation "col" => Fin.natAdd (publicSamples k)

open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Restriction
open Worst.Fragile (prefixTest prefixResponse prefix_menu)
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)
local notation "g" => native k
variable {r : ℕ → ℕ} (e : LayoutAt r k)
local notation "Ext" => Masks (modulus k) (N - r k) M
local notation "L" => HalfAt r k
local notation "U" => Bits (r k)
local notation "Y" => Bits (N - r k)
local notation "merge" => Restriction.join e Bool
local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g pub

variable {I : Type} [Fintype I] (κ : Secret k → I)

noncomputable def unchanged := paired κ (fun s t ↦ if s = t then (1:ℝ) else 0)

theorem unchanged_bound :
    unchanged k κ ≤ (Fintype.card I : ℝ) / Fintype.card (Secret k) := by
  obtain ⟨book,hb⟩ := best_label κ (fun s t ↦ if s = t then (1:ℝ) else 0)
  refine hb.trans ?_
  rw [Fintype.expect_eq_sum_div_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  let S := Finset.univ.filter fun s ↦ s = book (κ s)
  have hs : S.card ≤ Fintype.card I := by
    have hi : Set.InjOn κ (S : Set (Secret k)) := by
      intro a ha b hb' he
      exact (Finset.mem_filter.mp ha).2.trans
        ((congrArg book he).trans (Finset.mem_filter.mp hb').2.symm)
    simpa using Finset.card_le_card_of_injOn (s := S) (t := Finset.univ)
      κ (fun _ _ ↦ Finset.mem_univ _) hi
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr hs

local notation "d" => depth k
open Tangent.Clique.Direct.Flip.Original (size_eq)

theorem unchanged_profile : unchanged k (profile k) ≤ ((N:ℝ)+1) * (1/2:ℝ)^d := by
  refine (unchanged_bound k _).trans ?_
  simp only [Secret,Bits,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,Polynomial.eval_add,Polynomial.eval_one,size_eq,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  have hh : N-d+d = N := Nat.sub_add_cancel (by have := fits_pairs k; omega)
  conv_lhs => rhs; rw [← hh,pow_add]
  rw [one_div,inv_pow]
  exact le_of_eq (by field_simp)

open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

theorem unchanged_small :
    negligible (fun j ↦ ENNReal.ofReal (unchanged j (profile j))) := by
  refine negligible_of_le ?_ (scaled (Tangent.Clique.Direct.Flip.Original.size+1)
    DiscreteGaussianTail.half_pow_negligible)
  intro j
  apply ENNReal.ofReal_le_ofReal
  conv_rhs => rw [Polynomial.eval_add,Polynomial.eval_one,size_eq,Nat.cast_add,Nat.cast_one]
  refine (unchanged_profile j).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  unfold depth scale
  nlinarith

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
