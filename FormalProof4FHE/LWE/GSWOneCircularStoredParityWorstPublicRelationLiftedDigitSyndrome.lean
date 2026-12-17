import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitSplitGame

/-! # Replacing the syndrome by a fresh independent uniform target -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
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

open Correction.Affine.Lossy (noise flood negligible_noise)
local notation "slope" => Prod.fst (Correction.Affine.genuine k)

open Correction.Affine.Rigidity.Public
open Correction.Affine.Rigidity.Public.Rows.Projection (raw)
open IntervalCover.Circuit.Gates.Validation
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (BatchSize)
attribute [local instance] response_dim

open TFHE.NoiseBounds LatticeCrypto
local notation "D" => scale k
local notation "Mat" => Matrix (Fin D) (Fin N) R
local notation "Vec" => Fin N → R
local notation "DD" => Fin (size k)

open Correction.Affine.Rigidity.Public.Rows.Projection.Dual (mag half close)
open LeftoverHash
local notation "χ" => RecursiveQuadraticParameters.narrow k
local notation "challenge" => binary D N χ
local notation "boundN" => N * narrowPrecision k
local notation "In" => Mat × Vec
local notation "inputsN" => batch (modulus k) D N W


open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
open Tangent.Clique.Direct.Flip.Original (size_eq)

open Disclosure.Selective (codeWires feedPoly extractPoly decodeAt)
local notation "liftBits" => fun A : Mat ↦ embedRows k (bits k A)
local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "Ct" => Matrix (Fin N) DD R

local notation "RangeY" => Fin D → R
local notation "Key" => Mat × RangeY
local notation "coinsA" => ($ᵗ Mat)

def syndrome (A : Mat) (s : Secret k) : RangeY := A *ᵥ binaryEmbed s

theorem syndrome_universal : IsTwoUniversal Mat (Secret k) (RangeY) (syndrome k) := by
  have hu := Sketch.universal (q := modulus k) (m := D) (n := N)
    (AddMonoidHom.id (RangeY)) (fun _ ↦ 0) (fun x ↦ ⟨x,rfl⟩)
  let tr : Mat ≃ Matrix (Fin N) (Fin D) R :=
    ⟨Matrix.transpose,Matrix.transpose,transpose_transpose,transpose_transpose⟩
  intro s t h
  have hc := hu s t h
  simp only [Sketch.hash,add_zero,AddMonoidHom.id_apply] at hc
  rw [Fintype.card_congr tr]
  refine le_trans (Nat.mul_le_mul_right _ ?_) hc
  apply Finset.card_le_card_of_injOn tr
  · intro A ha
    obtain ⟨_,he⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    change binaryEmbed s ᵥ* A.transpose = binaryEmbed t ᵥ* A.transpose
    rw [vecMul_transpose,vecMul_transpose]
    exact he
  exact tr.injective.injOn

noncomputable def targetLoss :=
  Triangle.FreeMask.Extract.loss (modulus k) N (size k)

theorem target_close : tvDist (hashed (syndrome k)) ($ᵗ Key) ≤ targetLoss k := by
  have hh := leftover_hash_lemma _ (syndrome_universal k)
  simp only [Secret,Fintype.card_fun,Fintype.card_fin,ZMod.card,Fintype.card_bool,
    Nat.cast_pow,Nat.cast_ofNat] at hh
  refine hh.trans ?_
  unfold targetLoss Triangle.FreeMask.Extract.loss
  have hl : D ≤ size k := Nat.le_self_pow (by decide : 3 ≠ 0) _
  have hq : (1:ℝ) ≤ modulus k := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (modulus k))
  gcongr

theorem target_bound (J : Key → ℝ) (hj : ∀ x, |J x| ≤ 1) :
    |expectation (hashed (syndrome k)) J - expectation ($ᵗ Key) J| ≤
      targetLoss k + targetLoss k := by
  refine (abs_expectation_sub_le_two_mul_bound_mul_tvDist _ _ _ 1 hj).trans ?_
  rw [mul_one,two_mul]
  exact add_le_add (target_close k) (target_close k)

noncomputable def fiber (A : Mat) (y : RangeY) :=
  Finset.univ.filter fun s ↦ syndrome k A s = y

noncomputable def conditional (J : Mat → Secret k → ℝ) (p : Key) :=
  (∑ s ∈ fiber k p.1 p.2, J p.1 s) / (fiber k p.1 p.2).card

theorem conditional_law (J : Mat → Secret k → ℝ) :
    expectation (hashed (syndrome k)) (conditional k J) =
      expectation coinsA fun A ↦ expectation secrets (J A) := by
  simp only [hashed,Span.bind_E,expectation_pure]
  apply congrArg (expectation _)
  funext A
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
  congr 1
  have hm : ∀ s ∈ Finset.univ, syndrome k A s ∈ Finset.univ := fun _ _ ↦ Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to (g := syndrome k A) hm]
  conv_rhs => rw [← Finset.sum_fiberwise_of_maps_to (g := syndrome k A) hm]
  apply Finset.sum_congr rfl
  intro u _
  trans ∑ _s ∈ fiber k A u, conditional k J (A,u)
  · exact Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]
  by_cases h : (fiber k A u).Nonempty
  · rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_div_cancel₀ _ (show ((fiber k A u).card : ℝ) ≠ 0 from
      (Nat.cast_pos.mpr (Finset.card_pos.mpr h)).ne')
  change _ = ∑ s ∈ fiber k A u, J A s
  simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem conditional_range (J : Mat → Secret k → ℝ) (h : ∀ A s, |J A s| ≤ 1)
    (p : Key) : |conditional k J p| ≤ 1 := by
  unfold conditional
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (fiber k p.1 p.2).card)]
  by_cases hz : (fiber k p.1 p.2).card = 0
  · simp [hz]
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)),one_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum (s := fiber k p.1 p.2) (fun s _ ↦ h p.1 s)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
