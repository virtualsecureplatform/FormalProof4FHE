import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeRotate

/-! # Exceptional targets with no unit coordinate -/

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



local notation "Q" => (Fintype.card (Y) : ℝ)
local notation "matrices" => ($ᵗ CType)
local notation "Label" => Fin (capacity k)


local notation "SpaceV" => EuclideanSpace ℝ (Secret k)
local notation "Dcard" => (Fintype.card (Secret k) : ℝ)

open Triangle.FreeMask.Extract.Row (pivot change undo act inverse adjacent)
local notation "targets" => ($ᵗ (Fin D → R))

def regular (y : Y) : Prop := ∃ i, IsUnit (y i)

theorem irregular_card :
    Fintype.card {y : Y // ¬regular k y} * 2^D ≤ Fintype.card (Y) := by
  let X := {y : Y // ¬regular k y}
  let g : X × (Fin D → Bool) → Y :=
    fun p i ↦ if p.2 i then p.1.val i + 1 else p.1.val i
  have hu (x : X) (i) : ¬IsUnit (x.val i) := fun h ↦ x.property ⟨i,h⟩
  have ha (x : X) (i) : IsUnit (x.val i + 1) :=
    (adjacent (x.val i) (by unfold modulus; exact ⟨_,rfl⟩)).resolve_left (hu x i)
  have hi : Function.Injective g := by
    rintro ⟨x,b⟩ ⟨z,c⟩ h
    have he : b = c := by
      funext i
      have hm := congrFun h i
      cases hb : b i <;> cases hc : c i <;> simp [g,hb,hc] at hm ⊢
      · exact hu x i (hm.symm ▸ ha z i)
      exact hu z i (hm ▸ ha x i)
    subst c
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    funext i
    have hm := congrFun h i
    cases hb : b i <;> simpa [g,hb] using hm
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,X]
    using Fintype.card_le_of_injective g hi

noncomputable def exceptional (y : Y) : ℝ := if ¬ regular k y then 1 else 0

theorem irregular_mean :
    (expectation targets (exceptional k)) ≤ (1/2:ℝ)^D := by
  unfold exceptional
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,mul_one,← Fintype.card_subtype,div_pow,one_pow,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast irregular_card k

theorem irregular_small :
    negligible (fun j ↦ ENNReal.ofReal (expectation ($ᵗ (Fin (size j) → ZMod (modulus j)))
      (exceptional j))) := by
  refine negligible_of_le ?_ DiscreteGaussianTail.half_pow_negligible
  intro j
  apply ENNReal.ofReal_le_ofReal
  refine (irregular_mean j).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_)
  exact le_trans (show j ≤ scale j by unfold scale; omega) (Nat.le_self_pow (by decide : 3 ≠ 0) _)

theorem rare_actual :
    (expectation matrices fun C ↦ expectation secrets fun t ↦ exceptional k (imageOf k C t)) ≤
      (targetLoss k + targetLoss k) + expectation targets (exceptional k) := by
  have ht := target_bound k (fun p ↦ exceptional k p.2)
    (fun p ↦ by unfold exceptional; split <;> norm_num)
  have he : (expectation ($ᵗ Key) fun p ↦ exceptional k p.2) = expectation targets (exceptional k) := by
    rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div,
      Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
    simp only [Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul]
    field_simp
  rw [he] at ht
  simp only [hashed,Span.bind_E,expectation_pure] at ht
  exact sub_le_iff_le_add.mp ((le_abs_self _).trans ht)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
