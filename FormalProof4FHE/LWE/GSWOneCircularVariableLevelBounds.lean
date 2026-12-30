import FormalProof4FHE.LWE.GSWOneCircularHalfErrorSecurity

/-! # Varying the product coefficient at fixed mask precision -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.VariableLevel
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
open Recycle (encode)
open NativeTriangle (low test)
open IntervalCover (noise radiusAt)
open FreeSet (aux)
open TriangleCenter (center yes)
open TriangleShuffle (shuffle)
open FirstMask (draw)

/-! ## Separate noise bounds for mask expansion and the product correction -/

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

open NativeTriangle (realCost correction compiled_bound raise_source low_signal)
theorem separate (hp : p = v*h) (hq : q = u*v) (hl : q = l*p) {b : ℕ}
    (ha : 2^a = l*2^b) (hb : v ∣ 2^b) (hg : g.base = 2)
    (R t B C : ℕ) (hs : ∀ j : Fin g.levels, 2 ^ (j.val - a) * (l*C) ≤ 2^a)
    (F : Funs) (s : Bits d) (f : Body) (hf : ∀ i, (mag (f i)).natAbs ≤ C)
    (hr : ∀ i, (mag (low hp (f i))).natAbs ≤ B) :
    (𝔼 A : Mask, |yes (test u v (W R t) (correction e g pub a l) F
      (encode (binaryEmbed s) A (f + Triangle.signal b s))) -
      score (Reduction.draw G R t s 0) F|) ≤ realCost v u d M R t B a := by
  have he (i : Triangle.Index d) :
      (mag (low hp ((f + Triangle.signal (q := p) b s) i))).natAbs ≤ B := by
    rw [Pi.add_apply,map_add,low_signal hp s hb,add_zero]
    exact hr i
  have hx := TriangleCenter.real hp hq R t (correction e g pub a l) F s _ B he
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

/-! ## Choosing the product level independently of the recycled digits -/

section
variable (k z : ℕ)
local notation "W" => width k
local notation "w" => width (FreeSet.index k)
local notation "r" => (width (FreeSet.index k) / 3)
local notation "a" => (width k - z)
local notation "b" => (width (FreeSet.index k) - z)
local notation "l" => 2^(width k - width (FreeSet.index k))
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "u" => 2^(width k-width (FreeSet.index k)/3)
local notation "d" => aux k
local notation "M" => count k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "E" => IntervalTriangle.split k
local notation "rad" => radiusAt k
local notation "retry" => retries k
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "D" => 2^(width (FreeSet.index k) - 2*z)
local notation "offer" => ViewObserver k
local notation "Ks" => Bits (aux k)
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Test" => IntervalTriangle.Table k → ProbComp Bool
local notation "mag" => LatticeCrypto.centeredRepr
local notation "lo" => NativeTriangle.low (IntervalTriangle.small_split k)

def observer (F : offer) : Test :=
  NativeTriangle.reader E g pub a F l u v rad retry

def reader (F : offer) : Test :=
  OrderRank.chooseTest ($ᵗ Ks) fun y ↦ observer k z F ∘ shuffle b y

noncomputable def cost := IntervalTriangle.cost k + IntervalBits.loss k z

def Fits (f : Ys) : Prop :=
  (∀ i, (mag (f i)).natAbs ≤ D) ∧
    ∀ i, (mag (lo (f i))).natAbs ≤ B

theorem power (hz : z ≤ r) : 2^a = l*2^b := by
  have hw := (IntervalTriangle.widths k).2.2
  rw [← pow_add,show W-w+b = a by omega]

theorem scales (hz : z ≤ r) (j : Fin (native k).levels) :
    2^(j.val-a) * (l*D) ≤ 2^a := by
  have hw := (IntervalTriangle.widths k).2.2
  have hj : j.val < W := j.isLt
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem bound : NativeTriangle.realCost v u d M rad retry B a ≤ cost k z := by
  unfold cost IntervalTriangle.cost IntervalBits.loss NativeTriangle.realCost
  apply add_le_add_left
  refine (le_add_of_nonneg_right ?_).trans (le_add_of_nonneg_right ?_)
  · unfold Reduction.loss; positivity
  unfold Recycle.cost; positivity

theorem point (hz : z ≤ r) (F : offer) (s : Ks) (f : Ys) (hf : Fits k z f) :
    (𝔼 A : As, |yes (observer k z F (draw s (f + Triangle.signal b s) A)) -
      center k F s|) ≤ cost k z := by
  refine le_trans (le_of_eq ?_) ((separate E g pub a
    (IntervalTriangle.small_split k) (IntervalTriangle.large_split k)
    (IntervalTriangle.lift k) (power k z hz)
    (pow_dvd_pow 2 (show r ≤ b by omega)) rfl rad retry B D (scales k z hz)
    (Restriction.reduce E g pub F) s f hf.1 hf.2).trans (bound k z))
  exact (Fintype.expect_equiv Recycle.rows _ _ fun _ ↦ rfl).symm

end

end FormalProof4FHE.LWE.GSWOneCircular.VariableLevel
