import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitInverter

/-! # Inverting the uniform syndrome without a correlated observation -/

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

noncomputable def prize (F : Inverter k) (p : Key) : ℝ :=
  if syndrome k p.1 (F p) = p.2 then 1 else 0

noncomputable def ordinaryRate (F : Inverter k) := expectation ($ᵗ Key) (prize k F)

theorem ordinary_point (F : Inverter k) (A : Mat) (s : Secret k) :
    prize k F (expose k s A) ≤
      (if F (expose k s A) = s then (1:ℝ) else 0) +
        if ternary k A (subtractSecret k F s A) then 1 else 0 := by
  by_cases h : F (expose k s A) = s
  · unfold prize
    rw [ite_eq_left h]
    split_ifs <;> norm_num
  rw [ite_eq_right h,zero_add]
  unfold prize
  split
  next he =>
    have hh : sameHash k (bits k A) s (F (expose k s A)) := by
      unfold sameHash hash
      rw [pack_bits]
      exact he
    have hv := hash_sis k (bits k A) s _ hh h
    rw [pack_bits] at hv
    rw [subtractSecret,ite_eq_left hv]
  split <;> norm_num

theorem sparse_target :
    (Fintype.card (RangeY) : ℝ) / (2:ℝ)^N ≤ (1/2:ℝ)^k := by
  simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow,div_pow,one_pow]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hd : D ≤ size k := Nat.le_self_pow (by decide : 3 ≠ 0) _
  have hm := Triangle.FreeMask.Extract.margin k
  exact_mod_cast (Nat.mul_le_mul
    (Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne _)) hd)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 2*k by omega))).trans hm

theorem ordinary_fixed (F : Inverter k) :
    ∃ s, ordinaryRate k F ≤ (targetLoss k + targetLoss k) +
      ((1/2:ℝ)^k + kernelRate k (subtractSecret k F s)) := by
  obtain ⟨s,_,hs⟩ := Finset.exists_max_image Finset.univ
    (fun t ↦ kernelRate k (subtractSecret k F t)) Finset.univ_nonempty
  refine ⟨s,?_⟩
  have ht := target_bound k (prize k F) (fun p ↦ by unfold prize; split <;> norm_num)
  rw [abs_sub_comm] at ht
  refine (sub_le_iff_le_add.mp ((le_abs_self _).trans ht)).trans (add_le_add le_rfl ?_)
  simp only [hashed,Span.bind_E,expectation_pure]
  have hu (A : Mat) := Span.mono_E secrets (ordinary_point k F A)
  refine (Span.mono_E coinsA hu).trans ?_
  simp only [expectation_add]
  apply add_le_add
  · conv_rhs => rw [← expectation_const coinsA ((1/2:ℝ)^k)]
    apply Span.mono_E
    intro A
    exact (Disclosure.Selective.fixed_guess k (syndrome k A) (fun y ↦ F (A,y))).trans (sparse_target k)
  rw [swap coinsA secrets]
  conv_rhs => rw [← expectation_const secrets (kernelRate k (subtractSecret k F s))]
  exact Span.mono_E _ fun t ↦ hs t (Finset.mem_univ _)

theorem target_negligible : negligible (fun j ↦ ENNReal.ofReal (targetLoss j)) :=
  Triangle.FreeMask.Extract.negligible_loss

theorem ordinary_hard (hl : Hard scale) (B : Polynomial ℕ) (F : ∀ j, Inverter j)
    (hf : ∀ j, inverterFits j (F j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (ordinaryRate j (F j))) := by
  choose s hs using fun j ↦ ordinary_fixed j (F j)
  have hh := uniform_hard hl (extractPoly (exposeCost+B)) _
    (fun j ↦ subtract_gates j _ (s j) B (hf j))
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (hs j))
    (negligible_ofReal_add (negligible_ofReal_add target_negligible target_negligible)
      (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible hh))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
