import FormalProof4FHE.LWE.GSWOneCircularSplitCenterCompiler

/-! # A wider error allowance on multiples of the low modulus -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SplitCenter
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open IntervalTriangle (observer)
open TriangleCenter (center yes)
open TriangleShuffle (reader shuffle cut masks)
open SignedError (signs)
open Parity (combine)
open FirstMask (draw)
open scoped Topology

open FormalProof4FHE.BlockBinary

/-! ## Extra room for changes that vanish at the low precision -/

section

variable (k : ℕ)
local notation "d" => aux k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "rad" => radiusAt k
local notation "retry" => retries k
local notation "offer" => ViewObserver k
local notation "a" => width k - width (FreeSet.index k) / 3
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k) / 3
local notation "l" => 2^(width k - width (FreeSet.index k))
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "u" => 2^(width k-width (FreeSet.index k)/3)
local notation "E" => IntervalTriangle.split k
local notation "Ks" => Bits (aux k)
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "W" => width k
local notation "M" => count k
local notation "r" => width (FreeSet.index k) / 3 / 3
local notation "D" => (2^(width (FreeSet.index k)/3/3))^2
local notation "mag" => LatticeCrypto.centeredRepr
local notation "lowWord" => NativeTriangle.low (IntervalTriangle.small_split k)

def limit := v*D

def Fits (f : Ys) :=
  (∀ i, (mag (f i)).natAbs ≤ limit k) ∧
  (∀ i, (mag (lowWord (f i))).natAbs ≤ WideCenter.room k)

theorem flipped {f : Ys} (hf : Fits k f) (x : Ks) : Fits k (signs (cut x) f) := by
  refine ⟨fun i ↦ (TriangleShuffle.error x f i).le.trans (hf.1 i),fun i ↦ ?_⟩
  cases he : cut x i <;>
    simpa only [signs,SignedError.act,he,map_neg,LatticeCrypto.centeredRepr_natAbs_neg,
      Bool.false_eq_true,↓reduceIte] using hf.2 i

theorem large : 2^a ≤ 2^(W-r) := Nat.pow_le_pow_right (by decide) (by omega)

theorem scales (j : Fin (native k).levels) :
    2^(j.val-a) * (l*limit k) ≤ 2^(W-r) := by
  have hw := (IntervalTriangle.widths k).2.2
  have hj : j.val < W := j.isLt
  unfold limit
  rw [← pow_mul,← pow_add,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

noncomputable def cost := NativeTriangle.realCost v u d M rad retry D (W-r)

theorem point (F : offer) (s : Ks) (f : Ys) (hf : Fits k f) :
    (𝔼 A : As, |yes (observer k F (draw s (f + Triangle.signal b s) A)) -
      center k F s|) ≤ cost k := by
  refine le_trans (le_of_eq ?_) (split_bound E g pub a
    (IntervalTriangle.small_split k) (IntervalTriangle.large_split k)
    (IntervalTriangle.lift k) (IntervalTriangle.factor k)
    (pow_dvd_pow 2 (IntervalTriangle.widths k).1) rfl rad retry D (limit k) (W-r)
    (large k) (scales k) (Restriction.reduce E g pub F) s f hf.1 hf.2)
  exact (Fintype.expect_equiv Recycle.rows _ _ fun _ ↦ rfl).symm

end

theorem small : negligible (fun i ↦ ENNReal.ofReal (cost i)) := by
  have hr := scaled rowPolynomial IntervalTriangle.decay
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add (scaled NativeTriangle.cap WideCenter.rounding) hr) WideCenter.rounding)
  filter_upwards [FreeSet.ready] with i hi
  rw [rowPolynomial_eval]
  exact ENNReal.ofReal_le_ofReal
    (add_le_add (add_le_add (WideCenter.flood i) (IntervalTriangle.rates i hi.2.1).2) le_rfl)

/-! ## Concentration after adding multiples of the low modulus -/

section

variable (k : ℕ)
local notation "J" => FreeSet.index k
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "offer" => ViewObserver k
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k) / 3
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "Ks" => Bits (aux k)
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "honest" => GSWOneCircular.real (native k) (dimension k) (publicSamples k)
  (IntervalCover.noise k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "t" => width (FreeSet.index k) / 3
local notation "D" => (2^(width (FreeSet.index k)/3/3))^2
local notation "mag" => LatticeCrypto.centeredRepr
local notation "lowWord" => NativeTriangle.low (IntervalTriangle.small_split k)

theorem fits (f z : Ys)
    (hf : ∀ i, (mag (f i)).natAbs ≤ B)
    (hz : ∀ i, B+(mag (z i)).natAbs ≤ D) :
    Fits k (f+(v:R) • z) := by
  constructor
  · intro i
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    refine (centeredRepr_add_natAbs_le _ _).trans ?_
    have hp : (mag ((2:R)^t)).natAbs ≤ v := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using centeredRepr_natCast_natAbs_le
        (q := modulus J) v
    refine le_trans (Nat.add_le_add (hf i)
      ((centeredRepr_mul_natAbs_le _ _).trans (Nat.mul_le_mul_right _ hp))) ?_
    unfold limit
    refine le_trans ?_ (Nat.mul_le_mul_left _ (hz i))
    rw [Nat.left_distrib]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by positivity)) _
  · intro i
    have hx : lowWord ((2:R)^t) = 0 := by
      rw [map_pow,map_ofNat]
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self v
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,hx,zero_mul,add_zero]
    exact (NativeTriangle.low_small (IntervalTriangle.small_split k) _).trans
      ((hf i).trans (le_trans (Nat.le_add_right _ _) (hz i)))

theorem real (F : offer) (s : Ks) (f : Ys)
    (hf : Fits k f) :
    (𝔼 A : As, |yes (reader k F (draw s (f + Triangle.signal b s) A)) -
      score honest F|) ≤ cost k := by
  have ht : (𝔼 r : Ks, center k F (combine s r)) = score honest F := by
    rw [← TriangleCenter.mean]
    apply Fintype.expect_equiv (Parity.flipBy s)
    intro r
    rfl
  let X (A : As) := draw s (f + Triangle.signal b s) A
  have hx (A : As) :
      |yes (reader k F (X A)) - score honest F| ≤
        𝔼 r : Ks, |yes (observer k F (shuffle b r (X A))) - center k F (combine s r)| := by
    rw [TriangleShuffle.formula,← ht,← Finset.expect_sub_distrib]
    exact Finset.abs_expect_le _ _
  refine le_trans (Finset.expect_le_expect fun A _ ↦ hx A) ?_
  rw [Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro r _
  refine le_trans (le_of_eq ?_) (point k F (combine s r)
    (signs (cut r) f) (flipped k hf r))
  refine Fintype.expect_equiv (masks b r) _ _ fun A ↦ ?_
  unfold X
  rw [TriangleShuffle.apply_draw]

theorem ballot (F : offer) (s : Ks) (f : Ys)
    (hf : Fits k f)
    (r : ℕ) :
    |score (draw s (f + Triangle.signal b s) <$> ($ᵗ As)) (TriangleWeak.reader k r F) -
      VoteCurve.curve (TriangleWeak.levels k r) (yes (VoteCurve.toss (honest >>= F) (fair >>= F)))
        (score honest F)| ≤ 2^(TriangleWeak.levels k r) * cost k := by
  apply VoteCurve.transport _ (TriangleShuffle.reader k F) _ (honest >>= F)
  rw [map_eq_bind_pure_comp,Span.bind_E]
  simp only [Function.comp_apply,expectation_pure,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  exact real k F s f hf

end

theorem ballot_small (r : ℕ) :
    negligible (fun i ↦ ENNReal.ofReal (2^(TriangleWeak.levels i r)*cost i)) := by
  have h (i : ℕ) : 2^(TriangleWeak.levels i r) ≤ (TriangleWeak.cap r).eval i :=
    (Nat.pow_le_pow_left (by decide : 2 ≤ 5) _).trans (TriangleWeak.upper i r)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using! TriangleWeak.multiply (TriangleWeak.cap r) h small

end FormalProof4FHE.LWE.GSWOneCircular.SplitCenter
