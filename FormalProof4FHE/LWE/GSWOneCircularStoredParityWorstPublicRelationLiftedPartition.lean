import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedPrefix

/-! # A uniform bound over all layouts, secret lifts and message lists -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash LatticeCrypto
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows (Mask narrowBox)
open TFHE.NoiseBounds
open scoped Classical
variable (k : ℕ)

local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "Rad" => wideRadius k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "V" => Fin N → R

open Sum (inl inr)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has BatchSize)
open IntervalCover.Circuit.Gates.Validation (residue residueCost)
open GSWQuadraticPreimageGSW
local notation "W" => width k
local notation "sig" => StoredParity.signal (native k) pub
local notation "col" => Fin.natAdd (publicSamples k)

open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Restriction
open Worst.Fragile (prefixTest prefixResponse prefix_menu)
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)
local notation "g" => native k
variable {r : ℕ → ℕ} (e : LayoutAt r k)
local notation "Ext" => Masks (modulus k) (N - r k) M
local notation "L" => HalfAt r k
local notation "U" => Bits (r k)
local notation "Y" => Bits (N - r k)
local notation "merge" => Restriction.join e Bool
local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g pub

theorem conditional_eq (G : Algorithm k) (m : Secret k → Secret k) :
    attempt k G (fun s ↦ gadgetBlock k *ᵥ message k (m s) s) =
      𝔼 s, conditional k G s (m s) := by
  rw [coupling,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rfl

theorem self_eq (G : Algorithm k) : success k G = 𝔼 s, conditional k G s s := by
  rw [genuine]
  exact conditional_eq k G id

theorem slice_secure (hl : Hard r) (B P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun j ↦ ENNReal.ofReal (ε j)) ∧
      ∀ j, 3 ≤ j → ∀ G : Algorithm j, FitsAll j G (B.eval j) →
        ∀ (D : LayoutAt r j) (b : Bits (r j) → Bits (dimension j - r j))
          (t : Bits (r j) → Secret j), Described j D (P.eval j) b t →
          (𝔼 a, conditional j G (Restriction.join D Bool (a,b a)) (t a)) ≤ ε j := by
  let w : Polynomial ℕ := (Polynomial.X + 1)^2
  have hw (j : ℕ) : w.eval j = width j := by
    simp only [w,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
    rfl
  let C := B + w + (B + w) + 1 + 1 + 0 + 1
  obtain ⟨δ,hd,hu⟩ := prefix_menu C P hl
  refine ⟨fun j ↦ δ j + ((1/2:ℝ)^j + (1/2:ℝ)^j),
    negligible_ofReal_add hd (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible
      DiscreteGaussianTail.half_pow_negligible),?_⟩
  intro j hj G hg D b t ht
  have hf : Fits j (candidate j G) (C.eval j) := by
    simp only [C,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_zero,hw]
    exact decode_small j _ (small_unsigned j _ hg)
  refine le_trans (Finset.expect_le_expect fun a _ ↦ conditional_bound j hj G
    (Restriction.join D Bool (a,b a)) (t a)) ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add (slice_bound j D (candidate j G) (hu j hj _ hf D) b t ht) le_rfl

/-- For each pivot assignment, a permutation of the remaining bits.
Only the resulting graphs need affine descriptions. -/
def Partitioned (q : ℕ) (m : Secret k → Secret k) :=
  ∃ π : U → Equiv.Perm (Y), ∀ y : Y,
    Described k e q (fun a ↦ π a y) (fun a ↦ m (merge (a,π a y)))

theorem partition_bound (G : Algorithm k) (m : Secret k → Secret k) {q : ℕ} {δ : ℝ}
    (h : ∀ (b : U → Y) (t : U → Secret k), Described k e q b t →
      (𝔼 a, conditional k G (merge (a,b a)) (t a)) ≤ δ)
    (hm : Partitioned k e q m) :
    attempt k G (fun s ↦ gadgetBlock k *ᵥ message k (m s) s) ≤ δ := by
  obtain ⟨π,hπ⟩ := hm
  let v := fun s ↦ conditional k G s (m s)
  rw [conditional_eq,← Fintype.expect_equiv (merge) (fun x ↦ v (merge x)) v (fun _ ↦ rfl),
    ← Finset.univ_product_univ,Finset.expect_product]
  have he (a : U) : (𝔼 y : Y, v (merge (a,y))) = 𝔼 y : Y, v (merge (a,π a y)) :=
    (Fintype.expect_equiv (π a) _ _ fun _ ↦ rfl).symm
  simp_rw [he]
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun y _ ↦ h _ _ (hπ y)

theorem partition_secure (hl : Hard r) (B P : Polynomial ℕ) (G : ∀ j, Algorithm j)
    (hg : ∀ j, FitsAll j (G j) (B.eval j)) (D : ∀ j, LayoutAt r j)
    (m : ∀ j, Secret j → Secret j)
    (hm : ∀ᶠ j in Filter.atTop, Partitioned j (D j) (P.eval j) (m j)) :
    negligible (fun j ↦ ENNReal.ofReal (attempt j (G j)
      (fun s ↦ gadgetBlock j *ᵥ message j (m j s) s))) := by
  obtain ⟨ε,he,hu⟩ := slice_secure hl B P
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [hm,Filter.eventually_ge_atTop 3] with j hj hk
  exact ENNReal.ofReal_le_ofReal (partition_bound j (D j) _ _ (hu j hk _ (hg j) _) hj)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
