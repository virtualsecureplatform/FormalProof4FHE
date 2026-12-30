import FormalProof4FHE.LWE.GSWOneCircularSeedMenuBudget

/-! # One negligible error for adaptive choices on short tables -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SeedMenu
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

open Recycle (rows)
open NativeResize (ready)
open NativeTriangle (down)
open TriangleCenter (yes)
open FreeSet (aux rounds)

open SeedEnvelope (original blank)
open IntervalTriangle (observer)

/-! ## Selection from arbitrary jointly distributed short tables -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "offer" => ViewObserver k
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k) / 3
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "Ks" => Bits (aux k)
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Tr" => IntervalTriangle.Table k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "cost" => IntervalTriangle.cost k
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "M" => count k
local notation "R₀" => rounds k
local notation "fee" => (count k : ℝ) * (1/2:ℝ)^(width (FreeSet.index k))

variable {A J : Type} [Fintype A] [Nonempty A] [Fintype J]

def Marginal {V : Type} [Fintype V] (X : J → A → V) :=
  ∀ j (f : V → ℝ), (𝔼 x, f (X j x)) = 𝔼 y, f y

theorem fair_select (hr : 3 ≤ R₀) (hi : Fintype.card J ≤ 2^bits k)
    (X : J → A → Tr) (hx : Marginal X) (pick : A → J)
    (Y : A → Tr) (hy : ∀ x, down v (Y x) = down v (X (pick x) x)) (F : A → offer) :
    (𝔼 x, |yes (observer k (F x) (Y x)) - score fair (F x)|) ≤ fee := by
  have he (j : J) : 4 * (𝔼 x, blank k (X j x) ^ 2) ≤
      (M:ℝ)^2 * (Fintype.card (Recycle.Col v d) / (2:ℝ)^n) := by
    rw [hx j (fun y ↦ blank k y ^ 2)]
    exact SeedEnvelope.blank_cost k
  refine le_trans ?_ (RecycleVariance.rate (fun j x ↦ blank k (X j x)) pick he (space k hr hi))
  refine Finset.expect_le_expect fun x _ ↦ (SeedEnvelope.fair_at k (Y x) (F x)).trans_eq ?_
  rw [blank,blank,SeedEnvelope.joint,SeedEnvelope.joint,hy]

theorem honest_select (hr : 3 ≤ R₀) (he : B ≤ v) (hi : Fintype.card J ≤ 2^bits k)
    (X : J → A → As) (hx : Marginal X) (pick : A → J) (Y : A → As)
    (hy : ∀ x, SeedEnvelope.sift v (rows.symm (Y x)) =
      SeedEnvelope.sift v (rows.symm (X (pick x) x)))
    (s : A → Ks) (f : A → Ys)
    (hf : ∀ x i, (LatticeCrypto.centeredRepr (f x i)).natAbs ≤ B) (F : A → offer) :
    (𝔼 x, |yes (observer k (F x) (FirstMask.draw (s x)
        (f x + Triangle.signal b (s x)) (Y x))) -
      TriangleCenter.center k (F x) (s x)|) ≤ cost + fee := by
  have hd (j : J) : 4 * (𝔼 x, original k (X j x) ^ 2) ≤
      (M:ℝ)^2 * (Fintype.card (Recycle.Vec v d) / (2:ℝ)^n) := by
    rw [hx j (fun y ↦ original k y ^ 2)]
    exact SeedEnvelope.original_cost k
  have ha := RecycleVariance.rate (fun j x ↦ original k (X j x)) pick hd (mask_space k hr hi)
  refine le_trans ?_ (add_le_add (le_refl cost) ha)
  conv_rhs => lhs; rw [← Finset.expect_const (ι := A) Finset.univ_nonempty cost]
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun x _ ↦
    (SeedEnvelope.honest_at k he (Y x) (s x) (f x) (hf x) (F x)).trans_eq ?_
  rw [original,original,SeedEnvelope.masks,SeedEnvelope.masks,hy]

end

/-! ## Adaptive translations and a common negligible bound -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "offer" => ViewObserver k
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k) / 3
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "Ks" => Bits (aux k)
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Tr" => IntervalTriangle.Table k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "cost" => IntervalTriangle.cost k
local notation "R₀" => rounds k
local notation "fee" => (count k : ℝ) * (1/2:ℝ)^(width (FreeSet.index k))

variable {J : Type} [Fintype J]

omit [Fintype J] in
theorem permute {V : Type} [Fintype V] (e : J → Equiv.Perm V) :
    Marginal (fun j x ↦ e j x) := fun j _ ↦ Fintype.expect_equiv (e j) _ _ fun _ ↦ rfl

theorem edited (hr : 3 ≤ R₀) (hi : Fintype.card J ≤ 2^bits k)
    (z : J → Tr) (pick : Tr → J) (Y : Tr → Tr)
    (hy : ∀ X, down v (Y X) = down v (X + z (pick X))) (F : Tr → offer) :
    (𝔼 X, |yes (observer k (F X) (Y X)) - score fair (F X)|) ≤ fee :=
  fair_select k hr hi _ (permute (fun j ↦ Equiv.addRight (z j))) pick Y hy F

theorem genuine (hr : 3 ≤ R₀) (he : B ≤ v) (hi : Fintype.card J ≤ 2^bits k)
    (z : J → As) (pick : As → J) (s : As → Ks) (f : As → Ys)
    (hf : ∀ A i, (LatticeCrypto.centeredRepr (f A i)).natAbs ≤ B) (F : As → offer) :
    (𝔼 A, |yes (observer k (F A) (FirstMask.draw (s A) (f A + Triangle.signal b (s A))
      (A + z (pick A)))) - TriangleCenter.center k (F A) (s A)|) ≤ cost + fee :=
  honest_select k hr he hi _ (permute (fun j ↦ Equiv.addRight (z j))) pick _
    (fun _ ↦ rfl) s f hf F

noncomputable def charge := fee

end

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

theorem price_small : negligible (fun i ↦ ENNReal.ofReal (charge i)) := by
  refine negligible_of_le ?_ (scaled rowPolynomial FreeSet.decay)
  intro i
  rw [rowPolynomial_eval]
  exact le_rfl

theorem both : negligible (fun i ↦ ENNReal.ofReal (IntervalTriangle.cost i + charge i)) :=
  negligible_ofReal_add IntervalTriangle.small_cost price_small

theorem ready : ∀ᶠ i in atTop, 3 ≤ rounds i ∧
    narrowPrecision (FreeSet.index i) ≤ 2^(width (FreeSet.index i)/3) :=
  (FreeSet.growing.eventually (eventually_ge_atTop 3)).and IntervalTriangle.enough

end FormalProof4FHE.LWE.GSWOneCircular.SeedMenu
