import FormalProof4FHE.LWE.GSWOneCircularHiddenRowSecurity

/-! # Average accuracy for all row choices on the same table -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RowCenter
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open TriangleCenter (yes)
open FirstMask (draw)
open SampleMix (fixed)
open CoupledVote (paired actual reference)
open HiddenRow (erase trial)

/-! ## Averaging a row change on the same input table -/

section

variable {k d : ℕ}
local notation "Ks" => Bits d
local notation "As" => Restriction.Masks (modulus k) d (Nat.choose d 2)
local notation "Ys" => Fin (Nat.choose d 2) → ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2)
local notation "Test" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2) → ProbComp Bool

theorem averaged (D : Test) (p : Fin d) (X : Tr) :
    yes (erase p D X) = 𝔼 r : Ys, yes (D (HiddenRow.add p r X)) := by
  simp only [erase,OrderRank.chooseTest,yes,Function.comp_apply,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]

theorem change (s : Ks) (e : Ys) (p : Fin d) (D : Test) (c : ℝ) :
    (expectation (fixed s e) fun X ↦ |yes (erase p D X) - c|) ≤
      expectation (if s p then $ᵗ Tr else fixed s e) fun X ↦ |yes (D X) - c| := by
  let j (X : Tr) := |yes (D X) - c|
  have ha (X : Tr) : |yes (erase p D X) - c| ≤ 𝔼 r : Ys, j (HiddenRow.add p r X) := by
    rw [averaged]
    refine le_trans ?_ (Finset.abs_expect_le _ _)
    rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
  refine (Span.mono_E _ ha).trans (le_of_eq ?_)
  have he : (expectation (fixed s e) fun X ↦ 𝔼 r : Ys, j (HiddenRow.add p r X)) =
      𝔼 r : Ys, 𝔼 A : As, j (draw s (e - if s p then r else 0) A) := by
    rw [fixed,map_eq_bind_pure_comp,Span.bind_E]
    simp only [Function.comp_apply,expectation_pure,SquaredBias.expectation_uniform_eq_sum_div,
      ← Fintype.expect_eq_sum_div_card]
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun r _ ↦ ?_
    refine Fintype.expect_equiv (Equiv.addRight (HiddenRow.one p r)) _ _ fun A ↦ ?_
    rw [HiddenRow.entry]
    rfl
  rw [he]
  cases hs : s p
  · simp only [Bool.false_eq_true,↓reduceIte,sub_zero,Finset.expect_const Finset.univ_nonempty]
    rw [fixed,map_eq_bind_pure_comp,Span.bind_E]
    simp only [Function.comp_apply,expectation_pure,SquaredBias.expectation_uniform_eq_sum_div,
      ← Fintype.expect_eq_sum_div_card,j]
  · simp only [↓reduceIte,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
    rw [Finset.expect_comm,← Finset.univ_product_univ,Finset.expect_product]
    refine Finset.expect_congr rfl fun A _ ↦ ?_
    let E := (Equiv.subLeft e).trans (Equiv.addLeft (binaryEmbed s ᵥ* A))
    exact Fintype.expect_equiv E _ _ fun _ ↦ rfl

end

/-! ## Simultaneous error estimates at all row positions -/

section

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "offer" => ViewObserver k
local notation "Tr" => IntervalTriangle.Table k
local notation "cost" => IntervalTriangle.cost k
local notation "J" => FreeSet.index k
local notation "d" => aux k
local notation "Ks" => Bits (aux k)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))

noncomputable def values (F : offer) (X : Tr) (p : Fin d) :=
  yes (erase p (paired k F) X)

noncomputable def center (F : offer) (c : Bool) :=
  if c then yes (reference k F) else yes (actual k F)

theorem step (hv : B ≤ v) (F : offer) (s : Ks) (e : Ys)
    (he : ∀ j, (LatticeCrypto.centeredRepr (e j)).natAbs ≤ B) (p : Fin d) :
    (expectation (trial k s e) fun X ↦ |values k F X p - center k F (s p)|) ≤ cost := by
  refine (change s _ p _ _).trans ?_
  cases h : s p
  · exact HiddenRow.paired_fixed k hv F s e he
  · exact CoupledVote.ideal k F

noncomputable def distance (F : offer) (s : Ks) (X : Tr) :=
  ∑ p, |values k F X p - center k F (s p)|

theorem everywhere (hv : B ≤ v) (F : offer) (s : Ks) (e : Ys)
    (he : ∀ j, (LatticeCrypto.centeredRepr (e j)).natAbs ≤ B) :
    expectation (trial k s e) (distance k F s) ≤ (d:ℝ) * cost := by
  have ht := Finset.sum_le_sum (s := Finset.univ) fun p _ ↦ step k hv F s e he p
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  refine le_trans (le_of_eq ?_) ht
  simp only [expectation,distance,Finset.mul_sum]
  exact Finset.sum_comm

theorem witness {X : Type} [Fintype X] (μ : ProbComp X) (f : X → ℝ) (c : ℝ)
    (h : expectation μ f ≤ c) : ∃ x, f x ≤ c := by
  by_contra! hn
  have hp : (∑ i, Pr[= i | μ].toReal) = 1 :=
    Tangent.Clique.Direct.Reorder.Block.Fixed.total μ
  obtain ⟨x,_,hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hp.trans_ne one_ne_zero)
  refine h.not_gt ?_
  conv_lhs => rw [← expectation_const μ c]
  unfold expectation
  exact Finset.sum_lt_sum
    (fun i _ ↦ mul_le_mul_of_nonneg_left (hn i).le ENNReal.toReal_nonneg)
    ⟨x,Finset.mem_univ _,mul_lt_mul_of_pos_left (hn x)
      (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx))⟩

theorem close (hv : B ≤ v) (F : offer) (s : Ks) :
    ∃ X, distance k F s X ≤ (d:ℝ)*cost := by
  apply witness (trial k s 0)
  apply everywhere k hv F s
  intro j
  simpa only [Pi.zero_apply,Nat.cast_zero] using
    (centeredRepr_natCast_natAbs_le (q := modulus J) 0).trans (Nat.zero_le B)

end

theorem scaled_cost : negligible
    (fun i ↦ ENNReal.ofReal ((aux i:ℝ)*IntervalTriangle.cost i)) :=
  TriangleWeak.multiply Tangent.Clique.Direct.Flip.Original.size
    (fun i ↦ by rw [Tangent.Clique.Direct.Flip.Original.size_eq]; exact IntervalTriangle.room i)
    IntervalTriangle.small_cost

end FormalProof4FHE.LWE.GSWOneCircular.RowCenter
