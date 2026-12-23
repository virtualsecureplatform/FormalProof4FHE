import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePairGame

/-! # Short relations on a planted matrix with one opening disclosed -/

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



noncomputable def firstMean (J : CType → Secret k → ℝ) :=
  expectation secrets fun s ↦ expectation secrets fun t ↦
    if s = t then 0 else expectation ($ᵗ CType) fun C ↦ J (plant k s t C) s

theorem first_upper (J : CType → Secret k → ℝ) (hj : ∀ C s, J C s = 0 ∨ J C s = 1) :
    firstMean k J ≤ (singleMean k J + singleMean k J) + (1/2:ℝ)^k := by
  let U := fun C s ↦ 1 - J C s
  have hn : singleMean k J + singleMean k U = 1 := by
    simp only [singleMean,← expectation_add,U,add_sub_cancel,expectation_const]
  have ht : firstMean k J + twins k U ≤ 1 := by
    unfold firstMean twins
    conv_rhs => rw [← expectation_const secrets (1:ℝ)]
    rw [← expectation_add]
    apply Span.mono_E
    intro s
    rw [← expectation_add]
    conv_rhs => rw [← expectation_const secrets (1:ℝ)]
    apply Span.mono_E
    intro t
    by_cases he : s = t
    · simp [he]
    rw [ite_eq_right he,ite_eq_right he,← expectation_add]
    conv_rhs => rw [← expectation_const ($ᵗ CType) (1:ℝ)]
    apply Span.mono_E
    intro C
    unfold U
    rcases hj (plant k s t C) s with h|h <;>
      rcases hj (plant k s t C) t with g|g <;> norm_num [h,g]
  have hu := twins_lower k U (fun C s ↦ by unfold U; rcases hj C s with h|h <;> norm_num [h])
  nlinarith [sq_nonneg (singleMean k U - 1)]


abbrev Options (r : ℕ) := Secret k → Fin (r+1) → RelationSolver k

variable {r : ℕ}

noncomputable def found (G : Options k r) (C : CType) (s : Secret k) : ℝ :=
  if ∃ i, relationOK k (G s i) C then 1 else 0

theorem best_option (G : Options k r) :
    ∃ s i, singleMean k (found k G) ≤ ((r+1:ℕ):ℝ) * relationRate k (G s i) := by
  obtain ⟨⟨s,i⟩,_,hm⟩ := Finset.exists_max_image Finset.univ
    (fun p : Secret k × Fin (r+1) ↦ relationRate k (G p.1 p.2)) Finset.univ_nonempty
  refine ⟨s,i,?_⟩
  rw [singleMean,swap ($ᵗ CType) secrets]
  conv_rhs => rw [← expectation_const secrets (((r+1:ℕ):ℝ) * relationRate k (G s i))]
  apply Span.mono_E
  intro t
  let J := fun (l : Fin (r+1)) (C : CType) ↦ if relationOK k (G t l) C then (1:ℝ) else 0
  trans expectation ($ᵗ CType) fun C ↦ ∑ l, J l C
  · apply Span.mono_E
    intro C
    have hn (l) : 0 ≤ J l C := by unfold J; split <;> norm_num
    unfold found
    split
    next h =>
      obtain ⟨l,hl⟩ := h
      exact (show 1 ≤ J l C from (ite_eq_left hl).ge).trans
        (Finset.single_le_sum (f := fun u ↦ J u C) (fun u _ ↦ hn u) (Finset.mem_univ l))
    exact Finset.sum_nonneg fun l _ ↦ hn l
  rw [Span.sum_E _ J]
  trans ∑ _l : Fin (r+1), relationRate k (G s i)
  · apply Finset.sum_le_sum
    intro l _
    have he := hm (t,l) (Finset.mem_univ _)
    simp only [relationRate,Fintype.expect_eq_sum_div_card,← SquaredBias.expectation_uniform_eq_sum_div] at he
    rw [relationRate,Fintype.expect_eq_sum_div_card,← SquaredBias.expectation_uniform_eq_sum_div]
    exact he
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,le_refl]

theorem one_opening_secure (hs : UniformSIS) (B P : Polynomial ℕ)
    (G : ∀ j, Options j (P.eval j))
    (hg : ∀ j s l i, Has (codeWires j) (width j) (fun C ↦ G j s l C i) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (firstMean j (found j (G j)))) := by
  choose s i h using fun j ↦ best_option j (G j)
  have hu := Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle.scaled
    (P+1) (relation_secure hs B (fun j ↦ G j (s j) (i j)) (fun j ↦ hg j _ _))
  refine negligible_of_le ?_ (negligible_ofReal_add (negligible_ofReal_add hu hu)
    DiscreteGaussianTail.half_pow_negligible)
  intro j
  rw [Polynomial.eval_add,Polynomial.eval_one]
  apply ENNReal.ofReal_le_ofReal
  refine (first_upper j (found j (G j)) ?_).trans (add_le_add (add_le_add (h j) (h j)) le_rfl)
  intros
  unfold found
  split <;> simp

theorem one_opening_binary (hl : Hard depth) (B P : Polynomial ℕ)
    (G : ∀ j, Options j (P.eval j))
    (hg : ∀ j s l i, Has (codeWires j) (width j) (fun C ↦ G j s l C i) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (firstMean j (found j (G j)))) :=
  one_opening_secure (uniformSIS_of_binary hl) B P G hg

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
