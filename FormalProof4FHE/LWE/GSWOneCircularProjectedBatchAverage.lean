import FormalProof4FHE.LWE.GSWOneCircularProjectedBatchTranslation

/-! # Recovery of uniform binary keys from Hamming balls -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ProjectedBatch
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open NativeDiagonal (probe)
open DigitSlice (layer avg addAt)
open RowColumn (panel change)
open PairBalance (test)
open FreshEntropy (before)
open NativeMeasure (countAt)
open LocalReserve (average total triangle convex)
open OuterLWE (value predicted Close)
open ProjectionTest (Energy)

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Obs" => HelperEntropy.Observation k
local notation "idealView" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
variable (χ : ProbComp (ZMod (modulus k)))

theorem restore {A : Finset (Finset (Fin (dimension k)))} [Nonempty A]
    {d : ℕ} {β : ℝ} (h : ∀ t : Ks, Energy k
      (fun a : A ↦ FreshSphere.flip t a.val) (fun _ ↦ ()) d β)
    (D : offer) {ε : ℝ} (hc : Close k χ D d ε)
    (P : Ks → ℝ) (Z : Ks → Obs) {δ : ℝ}
    (hr : ∀ a : A, (𝔼 s, |P s - value k χ D s (Z (FreeSet.move a.val s))|) ≤ δ) :
    (𝔼 s, |P s - score idealView D|) ≤ δ + FreshEntropy.loss k * (ε+β) := by
  let R (a : A) (s : Ks) := value k χ D s (Z (FreeSet.move a.val s))
  let G (t : Ks) (a : A) := |value k χ D (FreeSet.move a.val t) (Z t) - score idealView D|
  have hm (a : A) : (𝔼 s, |R a s - score idealView D|) = 𝔼 t, G t a := by
    symm
    refine Fintype.expect_equiv (FreeSet.move a.val) _ _ fun t ↦ ?_
    have he : FreeSet.move a.val (FreeSet.move a.val t) = t := (FreeSet.move a.val).symm_apply_apply t
    simp only [G,R,he]
  have hb : (𝔼 a, 𝔼 t, G t a) ≤ FreshEntropy.loss k * (ε+β) := by
    rw [Finset.expect_comm]
    refine Finset.expect_le Finset.univ_nonempty fun t _ ↦ ?_
    have ht := translated_bound k χ _ _ (h t) D hc (fun _ ↦ Z t)
    exact ht
  refine le_trans ?_ (add_le_add le_rfl hb)
  rw [← Finset.expect_const (ι := A) Finset.univ_nonempty δ,← Finset.expect_add_distrib]
  refine Finset.le_expect Finset.univ_nonempty fun a _ ↦ ?_
  rw [← hm]
  refine le_trans ?_ (add_le_add (hr a) le_rfl)
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun s _ ↦ abs_sub_le _ (R a s) _

end

end FormalProof4FHE.LWE.GSWOneCircular.ProjectedBatch
