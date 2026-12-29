import FormalProof4FHE.LWE.GSWOneCircularWideCenterPrices

/-! # Concentration and centered voting throughout the wider error box -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WideCenter
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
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

section

variable (k : ℕ)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "rad" => radiusAt k
local notation "retry" => retries k
local notation "offer" => ViewObserver k
local notation "a" => width k - width (FreeSet.index k) / 3
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k) / 3
local notation "E" => IntervalTriangle.split k
local notation "Ks" => Bits (aux k)
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "honest" => GSWOneCircular.real (native k) (dimension k) (publicSamples k)
  (IntervalCover.noise k)
local notation "D" => (2^(width (FreeSet.index k)/3/3))^2

theorem point (F : offer) (s : Ks) (f : Ys)
    (hf : ∀ i, (LatticeCrypto.centeredRepr (f i)).natAbs ≤ D) :
    (𝔼 A : As, |yes (observer k F (draw s (f + Triangle.signal b s) A)) -
      center k F s|) ≤ cost k := by
  refine le_trans (le_of_eq ?_) (TriangleCenter.point E g pub a
    (IntervalTriangle.small_split k) (IntervalTriangle.large_split k)
    (IntervalTriangle.lift k) (IntervalTriangle.factor k)
    (pow_dvd_pow 2 (IntervalTriangle.widths k).1) rfl rad retry D (scales k)
    (Restriction.reduce E g pub F) s f hf)
  exact (Fintype.expect_equiv Recycle.rows _ _ fun _ ↦ rfl).symm

theorem real (F : offer) (s : Ks) (f : Ys)
    (hf : ∀ i, (LatticeCrypto.centeredRepr (f i)).natAbs ≤ D) :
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
    (signs (cut r) f) (fun i ↦ (TriangleShuffle.error r f i).le.trans (hf i)))
  refine Fintype.expect_equiv (masks b r) _ _ fun A ↦ ?_
  unfold X
  rw [TriangleShuffle.apply_draw]

theorem ballot (F : offer) (s : Ks) (f : Ys)
    (hf : ∀ i, (LatticeCrypto.centeredRepr (f i)).natAbs ≤ room k)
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

end FormalProof4FHE.LWE.GSWOneCircular.WideCenter
