import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedOrientationCoins

/-! # A public independent swap in every pair hides the entire message vector -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine (Secret)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "d" => depth k
local notation "w" => scale k ^ 3
local notation "H" => depth k * scale k ^ 3
local notation "Z" => Bits (H)
local notation "A" => Bits (depth k)
local notation "B" => Bits (H - depth k)

open GSWMixedStoredView Tangent
local notation "pp" => publicSamples k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pp)
local notation "C" => GSWQuadraticPreimageGSW.columns (native k) N
local notation "L" => TFHE.Gadget.Base.Parameters.levels (native k)

open Tangent.Clique.Direct.Reorder (template orbit_bound)
open Tangent.Clique.Direct.Reorder.Swap (path)
open Tangent.Clique.Direct.Complement (mark zero_score real_score)
local notation "Perm" => Equiv.Perm (Fin (dimension k))
variable (D : ViewObserver k)

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open Filter

variable (reader : Secret k → ViewObserver k) (post : Secret k → Secret k)

noncomputable def trials (s : Secret k) :=
  𝔼 c, difference k (reader (s ∘ parallelSwap k c)) s (post (s ∘ parallelSwap k c))

theorem on_group {δ : ℝ} (h : ∀ y, Bound k (reader y) δ) (z : Z) (b : B) :
    (𝔼 a, trials k reader post (key k z b a)) ≤ δ + if ¬ready k z then (1:ℝ) else 0 := by
  let o : A := fun _ ↦ false
  by_cases hz : ready k z
  · rw [ite_eq_right (not_not.mpr hz),add_zero]
    have he (a : A) : trials k reader post (key k z b a) =
        𝔼 c, difference k (reader (key k z b o ∘ parallelSwap k c)) (key k z b a)
          (post (key k z b o ∘ parallelSwap k c)) := by
      refine Fintype.expect_equiv (changeCoin k (orient k z b a) (orient k z b o)) _ _
        fun c ↦ ?_
      rw [coin_law k z hz b a o c]
    simp_rw [he]
    rw [Finset.expect_comm]
    exact Finset.expect_le Finset.univ_nonempty fun c _ ↦ h _ z b _
  rw [ite_eq_left hz]
  have hn : 0 ≤ δ := le_trans (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _)
    (h (key k z b o) z b (key k z b o))
  refine le_trans ?_ (le_add_of_nonneg_left hn)
  refine Finset.expect_le Finset.univ_nonempty fun a _ ↦
    Finset.expect_le Finset.univ_nonempty fun c _ ↦ ?_
  let s := key k z b a
  let D := reader (s ∘ parallelSwap k c)
  have hv := unit_range k D s (post (s ∘ parallelSwap k c))
  have hw := unit_range k D s (blank k)
  change |observe k D s (post (s ∘ parallelSwap k c)) - observe k D s (blank k)| ≤ 1
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

theorem trials_bound {δ : ℝ} (h : ∀ y, Bound k (reader y) δ) :
    (𝔼 s, trials k reader post s) ≤ δ + failure k := by
  rw [average]
  unfold failure
  conv_rhs => lhs; rw [← Finset.expect_const (Finset.univ_nonempty (α := Z)) δ]
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun z _ ↦
    Finset.expect_le Finset.univ_nonempty fun b _ ↦ on_group k reader post h z b

theorem coin_security (hl : Hard depth) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun j ↦ ENNReal.ofReal (δ j)) ∧
      ∀ j (O : Secret j → ViewObserver j), (∀ y, Within P j (O y)) → ∀ f, (𝔼 s, trials j O f s) ≤ δ j := by
  obtain ⟨δ,hd,hu⟩ := decision hl P
  exact ⟨fun j ↦ δ j + failure j,negligible_ofReal_add hd failure_small,
    fun j O hO f ↦ trials_bound j O f (fun y ↦ hu j _ (hO y))⟩

theorem coset (π ρ : Perm) :
    (𝔼 c, |centered k D (π * parallelSwap k c * ρ)|) ≤
      𝔼 s, trials k (fun _ ↦ D ∘ rewire k π⁻¹ ρ) id s := by
  have he (c : Z) : centered k D (π * parallelSwap k c * ρ) =
      centered k (D ∘ rewire k π⁻¹ ρ) (parallelSwap k c) := by
    rw [centered,centered,order_action,zero_action,inv_inv]
  simp_rw [he]
  unfold trials
  rw [Finset.expect_comm (f := fun s c ↦ difference k _ s (id (s ∘ parallelSwap k c)))]
  exact Finset.expect_le_expect fun c _ ↦ centered_bound k _ _

theorem matching_security (hl : Hard depth) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun j ↦ ENNReal.ofReal (δ j)) ∧
      ∀ j (O : ViewObserver j), Within P j O →
        ∀ π ρ : Equiv.Perm (Fin (dimension j)),
          (𝔼 c, |centered j O (π * parallelSwap j c * ρ)|) ≤ δ j := by
  obtain ⟨δ,hd,hu⟩ := coin_security hl P
  exact ⟨δ,hd,fun j O hO π ρ ↦
    (coset j O π ρ).trans (hu j _ (fun _ ↦ within_action j O _ _ P hO) id)⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
