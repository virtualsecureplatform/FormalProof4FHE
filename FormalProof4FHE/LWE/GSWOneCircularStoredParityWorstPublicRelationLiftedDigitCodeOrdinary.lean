import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeGame

/-! # Binary preimage search for the same uniform modular instance without offsets -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has)
open PublicRelation.ErrorBits (parity parity_val)
open Correction.Affine (Secret Body)
open Correction.Affine.Digits (active shift payoff rate endpoint)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "W" => width k
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)

open Disclosure.Selective.Counts
open Triangle.FreeMask.Extract (size)
open FormalProof4FHE.BlockBinary (matrixErrorSampler)
open Correction.Affine (cross)
open Correction.Affine.Rigidity.Public (swap)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "HType" => Matrix (Fin (size k)) (Fin M) R
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "err" => ProbComp.sampleIID (count k) (fresh k)
local notation "stepSize" => (2 : ZMod (modulus k)) ^ cutoff k
local notation "secrets" => ($ᵗ Secret k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)

open Disclosure.Selective
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine.Lossy (noise)
open LeftoverHash
local notation "D" => size k
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "Y" => Fin D → R
local notation "Key" => CType × (Fin D → R)
local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "L" => Prod.fst (Correction.Affine.genuine k)
attribute [local instance] response_dim


theorem sparse_target :
    (Fintype.card (Y) : ℝ) / (2:ℝ)^N ≤ (1/2:ℝ)^k := by
  simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow,div_pow,one_pow]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hd : D ≤ size k := le_rfl
  have hm := Triangle.FreeMask.Extract.margin k
  exact_mod_cast (Nat.mul_le_mul
    (Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne _)) hd)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 2*k by omega))).trans hm

def fitsInstance (g : Key → Secret k) (a : ℕ) :=
  ∀ s, SmallFinder k (fun C ↦ g (C,imageOf k C s)) a

noncomputable def ordinary (g : Key → Secret k) :=
  expectation ($ᵗ Key) fun p ↦ if imageOf k p.1 (g p) = p.2 then (1:ℝ) else 0

theorem ordinary_bound (g : Key → Secret k) {a : ℕ} (hg : fitsInstance k g a) :
    ordinary k g ≤ (targetLoss k + targetLoss k) + ((1/2:ℝ)^k + peak k a) := by
  have ht := target_bound k (fun p ↦ if imageOf k p.1 (g p) = p.2 then (1:ℝ) else 0)
    (fun p ↦ by split <;> norm_num)
  rw [abs_sub_comm] at ht
  refine (sub_le_iff_le_add.mp ((le_abs_self _).trans ht)).trans (add_le_add le_rfl ?_)
  simp only [hashed,Span.bind_E,expectation_pure]
  refine (check_bounds k (fun s C ↦ g (C,imageOf k C s)) hg).2.trans (add_le_add ?_ le_rfl)
  conv_rhs => rw [← expectation_const ($ᵗ CType) ((1/2:ℝ)^k)]
  apply Span.mono_E
  intro C
  exact (fixed_guess k (imageOf k C) (fun y ↦ g (C,y))).trans (sparse_target k)

theorem ordinary_hard (hl : Hard depth) (B : Polynomial ℕ)
    (F : ∀ j, Matrix (Fin (dimension j)) (Fin (size j)) (ZMod (modulus j)) ×
      (Fin (size j) → ZMod (modulus j)) → Secret j)
    (hf : ∀ j, fitsInstance j (F j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (ordinary j (F j))) :=
  negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (ordinary_bound j _ (hf j)))
    (negligible_ofReal_add (negligible_ofReal_add target_negligible target_negligible)
      (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible (peak_small hl B)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
