import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleBitSlice

/-! # The unconditional baseline for a guessed word -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "W" => (2 : ZMod (modulus k)) ^ cutoff k


local notation "E" => allBits k
local notation "sig" => Triangle.signal (q := modulus k) 0
local notation "V" => Vertices k
local notation "Piv" => Edges k

local notation "I" => Fin (dimension k)
local notation "entry" => Orbit.scalar (allBits k)

local notation "J" => Triangle.Index (dimension k)


attribute [local instance] dim_ne
local notation "T" => direction k
local notation "nSq" => (dimension k * dimension k : ℕ)

open IntervalCover.Circuit IntervalCover.Circuit.Gates.Validation
open IntervalCover.Circuit.Gates.Decode
variable (D : ViewObserver k)

local notation "μ" => path (direction k) (duration.eval k)
variable (i : Fin (dimension k)) (idx : ∀ j, Fin (dimension j)) (O : ∀ j, ViewObserver j)
    (hl : Hard dimension) (B : Polynomial ℕ) (ho : Small O B)

variable (m : ℕ)
local notation "Arr" => Fin m → Edges k
local notation "ν" => ProbComp.sampleIID m μ

variable (r : ℕ)
local notation "X" => Sample k
local notation "Y" => Edges k
local notation "𝒯" => target k
local notation "LeftFn" => Sample k → Edges k → Fin r → ℝ
local notation "RightFn" => Edges k → Fin r → ℝ

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (f : Guess k) (S : Finset (Fin (dimension k)))


variable (t : ↥S → Bool)

theorem uniform_word :
    (expectation ($ᵗ Secret k) fun s ↦ if takeBits k S s = t then (1:ℝ) else 0) =
      1 / 2 ^ S.card := by
  let C := {i : I // i ∉ S} → Bool
  let e : Secret k ≃ (↥S → Bool) × C :=
    Equiv.piEquivPiSubtypeProd (fun i ↦ i ∈ S) (fun _ ↦ Bool)
  rw [SquaredBias.expectation_uniform_eq_sum_div,
    Fintype.sum_equiv e (fun s ↦ if takeBits k S s = t then (1:ℝ) else 0) (fun p ↦ if p.1 = t then (1:ℝ) else 0) (fun _ ↦ rfl),
    Fintype.card_congr e,Fintype.sum_prod_type,Fintype.card_prod]
  have hc : (Fintype.card C : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_comm]
  simp [show Fintype.card (↥S → Bool) = 2^S.card by simp]
  field_simp

theorem slice_law :
    sliceGap k D S t =
      (expectation 𝒯 fun x ↦ if takeBits k S x.1 = t then readout k D x.2 else 0) -
      mean k (readout k D) * (1 / 2 ^ S.card) := by
  rw [← uniform_word k S t,← expectation_const_mul]
  simp only [target,expectation_map,source,Pair.instanceDraw,Span.bind_E,expectation_pure,
    actual,Prod.mk_add_mk,add_zero,add_assoc]
  rw [← SquaredBias.expectation_sub]
  apply congrArg (expectation _)
  funext s
  by_cases h : takeBits k S s = t
  · simp only [h,ite_true,mul_one,centered,atSecret]
    rw [Public.swap]
  simp [h,expectation_const]

theorem wins_target :
    wins k f = expectation 𝒯 (fun x ↦ if f (save x.2) = x.1 then (1:ℝ) else 0) := by
  let g : ∀ j, Guess j := Function.update (fun _ _ _ ↦ false) k f
  have he := Correction.diagonal g k
  simp only [g,Function.update_self] at he
  rw [he,target,expectation_map]
  rfl

theorem word_bound :
    wins k f ≤ 1 / 2 ^ S.card + ∑ u : ↥S → Bool, sliceGap k (agree k f S u) S u := by
  have hm : (∑ u : ↥S → Bool, mean k (readout k (agree k f S u))) = 1 := by
    unfold mean
    rw [← sum_expect _ (fun a u ↦ readout k (agree k f S u) a)]
    simp [agree_read,expectation_const]
  simp_rw [slice_law]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,hm,one_mul,add_sub_cancel,
    wins_target,← sum_expect 𝒯 (fun x u ↦ if takeBits k S x.1 = u then
      readout k (agree k f S u) x.2 else 0)]
  apply Span.mono_E
  intro x
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,agree_read]
  split
  · rename_i h
    simp [h]
  split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
