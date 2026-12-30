import FormalProof4FHE.LWE.GSWOneCircularSeedEnvelopeSeed

/-! # Common error bounds in the genuine and uniform experiments -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SeedEnvelope
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open Recycle (encode rows)
open NativeTriangle (low test)
open TriangleCenter (yes)
open FreeSet (aux)

/-! ## A fixed mask in the quadratic compilation -/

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
omit [NeZero h] in
theorem point (hp : p = v*h) (hq : q = u*v) (hl : q = l*p) {b : ℕ}
    (ha : 2^a = l*2^b) (hb : v ∣ 2^b) (hg : g.base = 2)
    (R t B : ℕ) (hs : ∀ j : Fin g.levels, 2 ^ (j.val - a) * (l*B) ≤ 2^a)
    (F : Funs) (s : Bits d) (A : Mask) (f : Body) (hf : ∀ i, (mag (f i)).natAbs ≤ B) :
    |yes (test u v (W R t) (correction e g pub a l) F
      (encode (binaryEmbed s) A (f + Triangle.signal b s))) -
      score (Reduction.draw G R t s 0) F| ≤ realCost v u d M R t B a + masks v M A := by
  have he (i : Triangle.Index d) :
      (mag (low hp ((f + Triangle.signal (q := p) b s) i))).natAbs ≤ B := by
    rw [Pi.add_apply,map_add,low_signal hp s hb,add_zero]
    exact (low_small hp (f i)).trans (hf i)
  have hx := real hp hq R t (correction e g pub a l) F s A _ B he
  refine (abs_sub_le _ _ _).trans ((add_le_add hx
    (show _ ≤ Reduction.loss M R t (2^a) from ?_)).trans ?_)
  swap
  · unfold NativeTriangle.realCost
    have hn : 0 ≤ Recycle.cost (d.choose 2) M (Fintype.card (Recycle.Vec v d)) := by
      unfold Recycle.cost
      positivity
    linarith only [hn]
  unfold NativeTriangle.correction
  rw [raise_source hl s ha]
  refine compiled_bound K G R t F s _ (2^a) ?_
  apply Core.compile_bound _ _ _ _ _ _ _ _ hg hs
  exact fun i ↦ (HelperEntropy.high_bound hl _).trans (Nat.mul_le_mul_left _ (hf i))

end

/-! ## Pointwise bounds for the stored observer at the interval parameters -/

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
local notation "cost" => IntervalTriangle.cost k
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "M" => count k

noncomputable def blank (X : Tr) := joint v M X
noncomputable def original (A : As) := masks v M (rows.symm A)

theorem blank_cost :
    4 * (𝔼 X : Tr, blank k X ^ 2) ≤ (M:ℝ)^2 * (Fintype.card (Recycle.Col v d) / (2:ℝ)^n) :=
  joint_mass (IntervalTriangle.small_split k)

theorem original_cost :
    4 * (𝔼 A : As, original k A ^ 2) ≤ (M:ℝ)^2 * (Fintype.card (Recycle.Vec v d) / (2:ℝ)^n) := by
  have hh := masks_mass (m := M) (r := n) («n» := d) (IntervalTriangle.small_split k)
  rw [← Fintype.expect_equiv rows.symm (fun A : As ↦ original k A ^ 2) _ (fun _ ↦ rfl)] at hh
  exact hh

theorem fair_at (X : Tr) (F : offer) : |yes (observer k F X) - score fair F| ≤ blank k X := by
  unfold score
  rw [← probOutput_congr rfl (Core.uniform_law E g pub F)]
  exact SeedEnvelope.fair (IntervalTriangle.large_split k)
    (UniformInterval.sample (modulus k) rad retry) (NativeTriangle.correction E g pub a l)
    (Restriction.reduce E g pub F) X

theorem honest_at (he : B ≤ v) (A : As) (s : Ks) (f : Ys)
    (hf : ∀ i, (LatticeCrypto.centeredRepr (f i)).natAbs ≤ B) (F : offer) :
    |yes (observer k F (FirstMask.draw s (f + Triangle.signal b s) A)) -
      TriangleCenter.center k F s| ≤ cost + original k A := by
  have hp := point E g pub a (IntervalTriangle.small_split k)
    (IntervalTriangle.large_split k) (IntervalTriangle.lift k) (IntervalTriangle.factor k)
    (pow_dvd_pow 2 (IntervalTriangle.widths k).1) rfl rad retry B (IntervalTriangle.scales k he)
    (Restriction.reduce E g pub F) s (rows.symm A) f hf
  refine hp.trans (add_le_add ?_ le_rfl)
  unfold IntervalTriangle.cost
  apply le_add_of_nonneg_right
  unfold Recycle.cost
  positivity

end

end FormalProof4FHE.LWE.GSWOneCircular.SeedEnvelope
