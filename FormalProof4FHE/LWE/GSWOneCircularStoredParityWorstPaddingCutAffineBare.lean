import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAffineWires

/-! # Binary LWE security with all exact carries retained -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}



open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)


local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k


open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)


open Disclosure.Selective.Counts (ticket_embed share share_lower)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (eventually_small scaled)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "BoxVec" => Fin (Fintype.card (Edge k)) → T

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {q : ℕ} [NeZero q]

variable {u : ℕ} [NeZero u]
local notation "PairMasks" => ShortMasks k u × ShortMasks k D
local notation "PairRows" => ShortRows k u × ShortRows k D

noncomputable def bareHit (g : (PairRows) → Secret k) (b : ℕ) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    flag (g (bareView k A s (integerBox k b x)) = s)

theorem bare_hit_eq (h : q ∣ D*D) (hq : q = u*D) (g : (PairRows) → Secret k) (b : ℕ) :
    bareHit k g b = basicHit k b (g ∘ divideRows k u ∘ reduceRows k h) := by
  unfold bareHit basicHit
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro s _
  let F := fun A : ShortMasks k q ↦ 𝔼 x, flag
    (g (divideRows k u (shortRows k A s (integerBox k b x) 0)) = s)
  refine Eq.trans (b := 𝔼 A, F A) ?_ ?_
  · apply Fintype.expect_equiv (Equiv.ofBijective _ (join_bijective k hq))
    intro A
    simp only [F,Equiv.ofBijective_apply,← bare_join k hq,divide_join k hq]
  rw [← project_average k h F]
  simp only [F,Function.comp_apply,reduce_basic]

theorem bare_hard (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Secret i,
        (∀ o, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i))
          {fun X ↦ g X o} (J.eval i)) →
        bareHit i g (rootRadius i) ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := basic_hard hl J
  refine ⟨ε,hε,?_⟩
  filter_upwards [h,root_dominates (smoothRadius 0),eventually_ge_atTop 4] with i hi' hb hk
  intro g hg
  have hd : quotientMod i ∣ radixSize i * radixSize i :=
    ⟨rootFactor i,(quotient_factor i hk).symm.trans (Nat.mul_comm _ _)⟩
  have hr : radixSize i = 2^(upperLength i) := by
    unfold Disclosure.Selective.Counts.radixSize
    rw [Disclosure.Selective.Counts.high_width i (by omega)]
    rfl
  have hw : quotientWidth i = lowLength i + upperLength i := by
    unfold quotientWidth lowLength upperLength
    omega
  have hq : quotientMod i = carryMod i * radixSize i := by
    unfold quotientMod carryMod
    rw [hw,pow_add,hr]
  have ht : lowLength i + upperLength i ≤ (width i-cutoff i)+(width i-cutoff i) := by
    have hn := Nat.le_of_dvd (Nat.mul_pos (NeZero.pos _) (NeZero.pos _) : 0 < radixSize i * radixSize i) hd
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [← hw,pow_add (2:ℕ) (width i-cutoff i)]
    exact hn
  rw [bare_hit_eq i hd hq]
  refine hi' _ _ ?_ ?_
  · simpa using (radius_fits i 0).trans hb
  intro o
  have he := bare_gates i (lowLength i) (upperLength i) hd rfl hr hq ht
  simpa only [pull,Set.image_singleton,zero_add,Function.comp_def] using!
    he.series ((hg o).subst (divideRows i (carryMod i) ∘ reduceRows i hd))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
