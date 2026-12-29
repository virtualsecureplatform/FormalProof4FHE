import FormalProof4FHE.LWE.GSWOneCircularTriangleCenterAverage

/-! # Uniform and fixed-secret centers for the stored observer -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.TriangleCenter
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open Extrapolate (score)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Recycle (rows encode)
open NativeTriangle (low test)

/-! ## A common center for each fixed secret, uniformly over bounded errors -/

section

variable {q p u v h l n d o : ℕ} [NeZero q] [NeZero p] [NeZero u] [NeZero v] [NeZero h] [NeZero l]
variable (e : Fin d ⊕ Fin o ≃ Fin n) (g : GSWGadget.Parameters q) (pub a : ℕ)
local notation "M" => errorCount g n pub
local notation "Mask" => Recycle.Table (Recycle.Vec p d) (d.choose 2)
local notation "Body" => Fin (d.choose 2) → ZMod p
local notation "Funs" => BatchTranscript (ZMod q) d (errorCount g n pub) → ProbComp Bool
local notation "K" => Core.compiler e a g pub
local notation "G" => Restriction.internal e g pub
local notation "loss" => Reduction.loss (errorCount g n pub)
local notation "W" => UniformInterval.sample q
local notation "mag" => LatticeCrypto.centeredRepr

open NativeTriangle (realCost correction compiled_bound raise_source low_signal low_small reader)
theorem point (hp : p = v*h) (hq : q = u*v) (hl : q = l*p) {b : ℕ}
    (ha : 2^a = l*2^b) (hb : v ∣ 2^b) (hg : g.base = 2)
    (R t B : ℕ) (hs : ∀ j : Fin g.levels, 2 ^ (j.val - a) * (l*B) ≤ 2^a)
    (F : Funs) (s : Bits d) (f : Body) (hf : ∀ i, (mag (f i)).natAbs ≤ B) :
    (𝔼 A : Mask, |yes (test u v (W R t) (correction e g pub a l) F
      (encode (binaryEmbed s) A (f + Triangle.signal b s))) -
      score (Reduction.draw G R t s 0) F|) ≤ realCost v u d M R t B a := by
  have he (i : Triangle.Index d) :
      (mag (low hp ((f + Triangle.signal (q := p) b s) i))).natAbs ≤ B := by
    rw [Pi.add_apply,map_add,low_signal hp s hb,add_zero]
    exact (low_small hp (f i)).trans (hf i)
  have hx := real hp hq R t (correction e g pub a l) F s _ B he
  refine le_trans ?_ (add_le_add hx (le_refl (Reduction.loss M R t (2^a))))
  conv_rhs =>
    rhs
    rw [← Finset.expect_const (ι := Mask) Finset.univ_nonempty (Reduction.loss M R t (2^a))]
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun A _ ↦ (abs_sub_le _ _ _).trans (add_le_add le_rfl ?_)
  unfold NativeTriangle.correction
  rw [raise_source hl s ha]
  refine compiled_bound K G R t F s _ (2^a) ?_
  apply Core.compile_bound _ _ _ _ _ _ _ _ hg hs
  exact fun i ↦ (HelperEntropy.high_bound hl _).trans (Nat.mul_le_mul_left _ (hf i))

end

/-! ## Conditional centers for the exact stored compiler -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)
open IntervalTriangle (observer Table)

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "rad" => radiusAt k
local notation "retry" => retries k
local notation "offer" => ViewObserver k
local notation "a" => width k - width (FreeSet.index k) / 3
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k) / 3
local notation "l" => 2^(width k - width (FreeSet.index k))
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "E" => IntervalTriangle.split k
local notation "Ks" => Bits (aux k)
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Tr" => IntervalTriangle.Table k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "honest" => GSWOneCircular.real (native k) (dimension k) (publicSamples k)
  (IntervalCover.noise k)
local notation "cost" => IntervalTriangle.cost k

noncomputable def center (F : offer) (s : Ks) :=
  score (Reduction.draw (Restriction.internal E g pub) rad retry s 0) (Restriction.reduce E g pub F)

theorem mean (F : offer) : (𝔼 s, center k F s) = score honest F := by
  unfold score IntervalCover.noise
  rw [← probOutput_congr rfl (Core.block_law E g pub rad retry F)]
  simp only [center,score,Core.block,bind_assoc,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]

theorem fair_bound (F : offer) :
    (𝔼 X : Tr, |yes (observer k F X) - score fair F|) ≤ cost := by
  unfold score
  rw [← probOutput_congr rfl (Core.uniform_law E g pub F)]
  refine le_trans (uniform (IntervalTriangle.small_split k) (IntervalTriangle.large_split k)
    (UniformInterval.sample (modulus k) rad retry) (NativeTriangle.correction E g pub a l)
      (Restriction.reduce E g pub F)) ?_
  unfold IntervalTriangle.cost
  apply le_add_of_nonneg_left
  unfold NativeTriangle.realCost Reduction.loss Recycle.cost
  positivity

theorem honest_bound (he : B ≤ v) (F : offer) (s : Ks) (f : Ys)
    (hf : ∀ i, (LatticeCrypto.centeredRepr (f i)).natAbs ≤ B) :
    (𝔼 A : As, |yes (observer k F (FirstMask.draw s (f + Triangle.signal b s) A)) -
      center k F s|) ≤ cost := by
  refine le_trans (le_of_eq ?_) ((point E g pub a
    (IntervalTriangle.small_split k) (IntervalTriangle.large_split k)
    (IntervalTriangle.lift k) (IntervalTriangle.factor k)
    (pow_dvd_pow 2 (IntervalTriangle.widths k).1) rfl rad retry B (IntervalTriangle.scales k he)
    (Restriction.reduce E g pub F) s f hf).trans ?_)
  · exact (Fintype.expect_equiv rows _ _ fun _ ↦ rfl).symm
  unfold IntervalTriangle.cost
  apply le_add_of_nonneg_right
  unfold Recycle.cost
  positivity

end

end FormalProof4FHE.LWE.GSWOneCircular.TriangleCenter
