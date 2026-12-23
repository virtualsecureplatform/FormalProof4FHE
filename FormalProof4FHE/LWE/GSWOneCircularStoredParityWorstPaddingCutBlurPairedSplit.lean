import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurPairedLaw

/-! # Preserving the paired disclosure under the quotient split -/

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

local notation "Tr" => ShortRows k (carryMod k) × ShortRows k D
local notation "Src" => carryWires k (carryMod k) (lowLength k) (upperLength k)




namespace Blur.Binary.Paired

local notation "ww" => ((width k - cutoff k) + (width k - cutoff k))
local notation "Row" => Fin N → T
local notation "Rows" => ShortRows k D
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

noncomputable def bare (U : Pairing k) (F : Secret k → (PairRows) → Bool)
    (b : ℕ) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    flag (F (hint k U s) (bareView k A s (integerBox k b x)) = true)

theorem split_law (h : q ∣ D*D) (hq : q = u*D) (U : Pairing k)
    (G : Secret k → (PairRows) → Bool) (b : ℕ) :
    bare k U G b =
      accept k U (fun t ↦ G t ∘ divideRows k u ∘ reduceRows k h) b := by
  unfold bare accept
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro s _
  let F := fun A : ShortMasks k q ↦ 𝔼 x, flag
    (G (hint k U s) (divideRows k u (shortRows k A s (integerBox k b x) 0)) = true)
  refine Eq.trans (b := 𝔼 A, F A) ?_ ?_
  · apply Fintype.expect_equiv (Equiv.ofBijective _ (join_bijective k hq))
    intro A
    simp only [F,Equiv.ofBijective_apply,← bare_join k hq,divide_join k hq]
  rw [← project_average k h F]
  simp only [F,Function.comp_apply,reduce_basic]

theorem bare_bound (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Pairing i)
        (G : Secret i → ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        U.left.card = Amplify.dim i →
        (∀ t, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {G t} (J.eval i)) →
        bare i U G (rootRadius i) ≤ reference i U G + ε i := by
  obtain ⟨ε,hε,h⟩ := basic hl J
  refine ⟨ε,hε,?_⟩
  filter_upwards [h,eventually_ge_atTop 4] with i hi' hk
  intro U G hu hg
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
  rw [split_law i hd hq]
  refine (hi' U _ hu ?_).trans ?_
  · intro t
    have he := bare_gates i (lowLength i) (upperLength i) hd rfl hr hq ht
    simpa only [pull,Set.image_singleton,zero_add,Function.comp_def] using!
      he.series ((hg t).subst (divideRows i (carryMod i) ∘ reduceRows i hd))
  exact add_le_add (Finset.expect_le_expect fun s _ ↦
    (split_density i hd hq (G (hint i U s))).le) le_rfl



end Blur.Binary.Paired

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
