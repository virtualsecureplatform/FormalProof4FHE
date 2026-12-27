import FormalProof4FHE.LWE.GSWOneCircularQuadraticPairPrice

/-! # Conditional variance on doubled shifts of unordered pairs -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.QuadraticEnergy
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativeBias (uniform_average iid_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split high)
open LeftoverHash (binarySubsetSum)

open DifferencePrice (total)
open QuadraticSpace (embed square cross freshAt average)
open QuadraticPair (paired balanced single_price)
open ResponseRank (translates)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

/-! ## Variation within a coset of the doubled shift group -/

section

variable {G : Type} [Fintype G] [AddCommGroup G]

/-- Center within the coset of the doubled shift group containing w. -/
noncomputable def centered (f : G → ℝ) (w : G) := f w - 𝔼 t, f (w + (t+t))

theorem difference (f : G → ℝ) (t : G) :
    (𝔼 w, (f w - f (w+(t+t)))^2) =
      2*((𝔼 w, f w * f w) - 𝔼 w, f (w+t) * f (w-t)) := by
  have he : (𝔼 w, f (w+(t+t))^2) = 𝔼 w, (f w)^2 :=
    Fintype.expect_equiv (Equiv.addRight (t+t)) _ _ fun _ ↦ rfl
  have hm : (𝔼 w, f w * f (w+(t+t))) = 𝔼 w, f (w+t) * f (w-t) := by
    refine Fintype.expect_equiv (Equiv.addRight t) _ _ fun w ↦ ?_
    change f w * f (w+(t+t)) = f (w+t+t) * f (w+t-t)
    rw [add_sub_cancel_right,add_assoc,mul_comm]
  simp only [sub_sq,Finset.expect_sub_distrib,Finset.expect_add_distrib,he,
    mul_assoc,← Finset.mul_expect,hm]
  simp only [sq]
  ring

theorem estimate (f : G → ℝ) :
    (𝔼 w, (centered f w)^2) ≤ 𝔼 t, 2*((𝔼 w, f w * f w) - 𝔼 w, f (w+t) * f (w-t)) := by
  simp_rw [← difference]
  rw [Finset.expect_comm]
  refine Finset.expect_le_expect fun w _ ↦ ?_
  have h := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun _ : G ↦ (1:ℝ))
    (fun t ↦ f w - f (w+(t+t)))
  simpa only [centered,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty,
    one_mul,one_pow] using h

end

/-! ## A uniform mean square for variations along high unordered pairs -/

section

variable (k : ℕ)
local notation "K" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Slot" => Matrix (Fin (dimension k)) (Fin (dimension k)) (ZMod (modulus k))
local notation "offer" => ViewObserver k

noncomputable def joint (d : offer) (t : Slot) :=
  𝔼 w, 𝔼 s, 𝔼 r, paired k d s r (w+t) (w-t)

theorem joint_eq (d : offer) (t : Slot) :
    joint k d t = 𝔼 A, 𝔼 w, average k d A (w+t) * average k d A (w-t) := by
  have he (A : Mask) (s r : K) :
      (𝔼 w, freshAt k d A s (w+t+cross k s r) * freshAt k d A r (w-t+cross k s r)) =
      𝔼 w, freshAt k d A s (w+t) * freshAt k d A r (w-t) := by
    refine Fintype.expect_equiv (Equiv.addRight (cross k s r)) _ _ fun w ↦ ?_
    change _ = freshAt k d A s (w+cross k s r+t) * freshAt k d A r (w+cross k s r-t)
    rw [add_right_comm w t,sub_add_eq_add_sub]
  unfold joint paired
  simp_rw [Finset.expect_comm (s := (Finset.univ : Finset K)) (t := (Finset.univ : Finset Mask))]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  simp_rw [Finset.expect_comm (s := (Finset.univ : Finset (Slot))) (t := (Finset.univ : Finset K))]
  simp_rw [he A]
  simp_rw [Finset.expect_comm (s := (Finset.univ : Finset K)) (t := (Finset.univ : Finset (Slot)))]
  simp only [← Finset.mul_expect,← Finset.expect_mul,QuadraticSpace.average]

noncomputable def energy (d : offer) := 𝔼 A, 𝔼 w, (centered (average k d A) w)^2

theorem total_variation (d : offer) :
    energy k d ≤ 𝔼 t, 2*(joint k d 0 - joint k d t) := by
  refine (Finset.expect_le_expect fun A _ ↦ estimate (average k d A)).trans ?_
  rw [Finset.expect_comm]
  simp only [← Finset.mul_expect,Finset.expect_sub_distrib,joint_eq,add_zero,sub_zero,le_refl]

theorem variations (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ d : ViewObserver i, Mixture (StoredParity.Circuit.wires i) d (P.eval i) →
        ∀ t, joint i d 0 - joint i d t ≤ ε i := by
  obtain ⟨ε,he,h⟩ := balanced hl P
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with i hi
  intro d hd t
  simp only [joint,add_zero,sub_zero,← Finset.expect_sub_distrib]
  refine Finset.expect_le Finset.univ_nonempty fun w _ ↦ ?_
  refine le_trans ?_ (hi (fun _ ↦ d) (fun _ ↦ hd) (fun _ ↦ w) (fun _ ↦ w) (fun _ ↦ t))
  exact Finset.expect_le_expect fun s _ ↦ Finset.expect_le_expect fun r _ ↦ le_abs_self _

/-- This variance estimate applies to every polynomial stored-key circuit. -/
theorem secure (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ d : ViewObserver i, Mixture (StoredParity.Circuit.wires i) d (P.eval i) →
        energy i d ≤ ε i := by
  obtain ⟨ε,he,h⟩ := variations hl P
  refine ⟨_,negligible_ofReal_add he he,?_⟩
  filter_upwards [h] with i hi
  intro d hd
  refine (total_variation i d).trans (Finset.expect_le Finset.univ_nonempty fun t _ ↦ ?_)
  rw [two_mul]
  exact add_le_add (hi d hd t) (hi d hd t)

end

end FormalProof4FHE.LWE.GSWOneCircular.QuadraticEnergy
