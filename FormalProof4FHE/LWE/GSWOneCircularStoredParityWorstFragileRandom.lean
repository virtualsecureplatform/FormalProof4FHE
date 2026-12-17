import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragilePrefix

/-! # Public prefix validation on affine faces -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (verify verified)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k) (fresh k)
open IntervalCover.Circuit.Gates.Validation (checkPoly)
open Correction.Affine.Rigidity.Public.Rows (rows index narrowBox accepts projection fraction)

theorem random_prefix (hk : 3 ≤ k) (X : Batch k) :
    Pr[= true | ($ᵗ Body k) >>= fun u ↦ prefixTest k f (save (X.1,X.2+u))].toReal ≤
      (1/2:ℝ)^k := by
  rw [BlockBinary.probOutput_bind_uniform_fintype_toReal,← Fintype.expect_eq_sum_div_card]
  let J := fun s : Secret k ↦ fun u : Body k ↦
    if accepts k (X.1,X.2+u) s then (1:ℝ) else 0
  have h (s : Secret k) : (𝔼 u, J s u) ≤
      (2*(wideRadius k:ℝ)+1)^rows k / (modulus k:ℝ)^rows k := by
    let a := X.2 - binaryEmbed s ᵥ* X.1
    let H := fun y : Fin (rows k) → R ↦ if narrowBox (wideRadius k) y then (1:ℝ) else 0
    have ht : (𝔼 u, J s u) = 𝔼 u : Body k, H (u ∘ index k) := by
      apply Fintype.expect_equiv (Equiv.addLeft a)
      intro u
      have hu : X.2 + u - binaryEmbed s ᵥ* X.1 = a + u := by unfold a; abel
      simp only [J,accepts,H,hu,Equiv.coe_addLeft]
    rw [ht,projection]
    exact fraction _
  refine le_trans (b := 𝔼 u, ∑ s, J s u) ?_ ?_
  · apply Finset.expect_le_expect
    intro u _
    refine le_trans ?_ (Finset.single_le_sum (f := fun s ↦ J s u)
      (fun s _ ↦ by unfold J; split <;> norm_num) (Finset.mem_univ (f (save (X.1,X.2+u)))))
    simp only [prefixTest,probOutput_pure,J,apply_ite ENNReal.toReal,ENNReal.toReal_one,
      ENNReal.toReal_zero,eq_comm (a := true),test_iff]
    exact le_rfl
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (fun s _ ↦ h s)).trans ?_
  simpa [Secret] using prefix_margin k hk

variable {r : ℕ → ℕ} (e : LayoutAt r k) (z : Batch k)
local notation "L" => HalfAt r k

noncomputable def prefixResponse (t : L) (s : Bits (r k)) :=
  Extrapolate.score (Twin.fixed (fresh k) M s)
    (onHalf g PP (prefixTest k f) e (pad e t + z))

set_option maxHeartbeats 500000 in
theorem random_prefixResponse (hk : 3 ≤ k) (s : Bits (r k)) :
    (𝔼 u : Body k, prefixResponse k f e z (0,u) s) ≤ (1/2:ℝ)^k := by
  have hp (u : Body k) : pad e ((0,u) : L) = ((0,u) : Batch k) := by
    refine Prod.ext ?_ rfl
    ext i j
    change Sum.elim (0 : Masks (modulus k) (r k) M)
      (0 : Masks (modulus k) (N-r k) M) (e.symm i) j = 0
    cases e.symm i <;> rfl
  have he (u : Body k) (x : L) :
      onHalf g PP (prefixTest k f) e (pad e (0,u) + z) x =
        prefixTest k f (save ((pad e x+z).1,(pad e x+z).2+u)) := by
    simp only [onHalf,Tangent.Clique.Direct.Reorder.Block.Fixed.shifted,liftObserver,hp,add_comm ((0,u) : Batch k),← add_assoc]
    exact congrArg (fun y ↦ prefixTest k f (save y)) (Prod.ext (add_zero _) rfl)
  simp only [prefixResponse,Extrapolate.score,show ∀ u : Body k,
      onHalf g PP (prefixTest k f) e (pad e (0,u)+z) =
        fun x ↦ prefixTest k f (save ((pad e x+z).1,(pad e x+z).2+u)) from
      fun u ↦ funext (he u)]
  rw [← StoredParity.average,probOutput_congr rfl (evalDist_bind_bind_swap _ _ _),
    PartialSearch.event]
  conv_rhs => rw [← expectation_const (Twin.fixed (fresh k) M s) ((1/2:ℝ)^k)]
  exact Span.mono_E _ (fun x ↦ random_prefix k f hk (pad e x+z))

theorem prefix_menu (P Q : Polynomial ℕ) (hl : Hard r) :
    ∃ ε : ℕ → ℝ, negligible (fun j ↦ ENNReal.ofReal (ε j)) ∧
      ∀ j, 3 ≤ j → ∀ F : Guess j, Fits j F (P.eval j) → ∀ (E : LayoutAt r j)
        (Z : Batch j) (t : Fin (Q.eval j) → HalfAt r j)
        (pick : Bits (r j) → Fin (Q.eval j)),
        (𝔼 s, prefixResponse j F E Z (t (pick s)) s) ≤ ε j := by
  obtain ⟨δ,hd,hu⟩ := uniform_menu (checkPoly P) Q hl
  refine ⟨fun j ↦ (1/2:ℝ)^j + (δ j + δ j),
    negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible
      (negligible_ofReal_add hd hd),?_⟩
  intro j hj F hf E Z t pick
  let D := prefixTest j F
  have hm := hu j D (prefix_size j F P hf) E (fun _ ↦ Z)
  let a := fun u : Body j ↦ 𝔼 s, prefixResponse j F E Z (0,u) s
  have hv : (𝔼 u, a u) ≤ (1/2:ℝ)^j := by
    unfold a
    rw [Finset.expect_comm]
    exact Finset.expect_le Finset.univ_nonempty fun s _ ↦ random_prefixResponse j F E Z hj s
  refine le_trans ?_ (add_le_add hv le_rfl)
  rw [← Finset.expect_const (s := Finset.univ (α := Body j)) Finset.univ_nonempty (δ j + δ j),
    ← Finset.expect_add_distrib]
  apply Finset.le_expect Finset.univ_nonempty
  intro u _
  refine le_trans ?_ (add_le_add le_rfl (add_le_add (hm t pick) (hm (fun _ ↦ (0,u)) pick)))
  unfold a
  rw [← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  have h1 := le_abs_self (diff j D E Z (t (pick s)) s)
  have h2 := neg_le_abs (diff j D E Z (0,u) s)
  unfold diff sensitivity at *
  unfold prefixResponse
  dsimp only [D] at *
  linarith only [h1,h2]


end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
