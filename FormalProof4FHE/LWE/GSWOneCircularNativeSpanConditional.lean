import FormalProof4FHE.LWE.GSWOneCircularNativeSpanFactor

/-! # Approximations on the joint and independent distributions -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeSpan
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open HelperEntropy

open NativeHints

open NativeAux

open LeftoverHash (binarySubsetSum)
variable {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
local notation "B" => Bits n
local notation "C" => Fin n → G
local notation "groupSize" => (Fintype.card G:ℝ)
local notation "Table" => Bits n → (Fin n → G) → G → ℝ

/-- The secret used for the hash is first equal to the message and then independent. -/
noncomputable def discrepancy (J W : Table) :=
  𝔼 s, (|profile (J s) s - profile (W s) s| + 𝔼 t, |profile (J s) t - profile (W s) t|)

private theorem abs_via (x y : ℝ) : |x| ≤ |x - y| + |y| := by
  simpa only [sub_zero] using abs_sub_le x y 0

theorem discrepancy_bound (J W : Table) :
    (𝔼 s, |fluctuation (J s) s|) ≤ discrepancy J W + 𝔼 s, |fluctuation (W s) s| := by
  rw [discrepancy,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  refine (abs_via _ _).trans (add_le_add ?_ le_rfl)
  rw [fluctuation,fluctuation,sub_sub_sub_comm,← Finset.expect_sub_distrib]
  exact (abs_sub _ _).trans (add_le_add le_rfl (Finset.abs_expect_le _ _))

theorem discrepancy_uniform (J W : Table) {η : ℝ}
    (h : ∀ s T z, |J s T z - W s T z| ≤ η) : discrepancy J W ≤ η + η := by
  have he (s t : B) : |profile (J s) t - profile (W s) t| ≤ η := by
    rw [profile,profile,← Finset.expect_sub_distrib]
    exact (Finset.abs_expect_le _ _).trans
      (Finset.expect_le Finset.univ_nonempty fun T _ ↦ h s T _)
  exact Finset.expect_le Finset.univ_nonempty fun s _ ↦ add_le_add (he s s)
    (Finset.expect_le Finset.univ_nonempty fun t _ ↦ he s t)

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "im" => HelperEntropy.Image k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k

local notation "cardS" => (Fintype.card (Bits (dimension k)) : ℝ)
local notation "cardI" => (Fintype.card (HelperEntropy.Image k) : ℝ)
local notation "Kernel" => Bits (dimension k) → Bits (dimension k) → ℝ

open Switch.Slice (coefficient)
local notation "Sets" => Bits (dimension k) → Finset (Bits (dimension k))

local notation "FieldTable" => Bits (dimension k) → (Fin (dimension k) → HelperEntropy.Image k) →
  HelperEntropy.Image k → ℝ

noncomputable def conditionalGap (d : offer) :=
  𝔼 s, |observe k d s s - observe k d s (blank k)|

theorem advantage_le (d : offer) :
    advantage g N pub (fresh k) d ≤ conditionalGap k d := by
  rw [advantage_eq]
  exact Finset.abs_expect_le _ _

def Close (hk : atRoot k ≤ k) (d : offer) (η : ℝ) :=
  ∃ W : FieldTable, Factored W (NativeHints.budget k) ∧
    discrepancy (conditionalCell k hk d) W ≤ η

theorem centered_close (hk : atRoot k ≤ k) (hs : (k+1)^5 ≤ remaining k)
    (d : offer) {η : ℝ} (h : Close k hk d η) :
    (𝔼 s, |center k hk d s s|) ≤ η + NativeHints.loss k := by
  obtain ⟨W,hW,hη⟩ := h
  have he (s : Ks) : center k hk d s s = fluctuation (conditionalCell k hk d s) s := by
    simp only [center,entry_given,fluctuation,profile]
  simp_rw [he]
  refine (discrepancy_bound _ W).trans (add_le_add hη ?_)
  apply Real.le_sqrt (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _) (by positivity) |>.mpr
  exact (factored_bound _ hW).trans (budget_le k hs)

theorem conditional_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) (η : ℕ → ℝ)
    (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (h : ∀ᶠ i in atTop, ∀ hi : atRoot i ≤ i, Close i hi (d i) (η i)) :
    negligible (fun i ↦ ENNReal.ofReal (conditionalGap i (d i))) := by
  obtain ⟨ε,he,hu⟩ := NativeAux.transfer hl P
  obtain ⟨δ,hδ,hm⟩ := uniform_labels hl P
  have hw := negligible_ofReal_add he hδ
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (negligible_ofReal_add hw hw)
    (negligible_ofReal_add hη loss_small))
  filter_upwards [smaller,space,hu,hm,h] with i hi hs ht ha hv
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (add_le_add (difference_error i hi (ht hi) _ (hd i) (ha _ (hd i)))
    (centered_close i hi hs _ (hv hi)))
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun _ _ ↦ abs_via _ _

theorem factored_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) (η : ℕ → ℝ)
    (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (h : ∀ᶠ i in atTop, ∀ hi : atRoot i ≤ i, Close i hi (d i) (η i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) :=
  negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (advantage_le i _))
    (conditional_secure hl P d hd η hη h)

end FormalProof4FHE.LWE.GSWOneCircular.NativeSpan
