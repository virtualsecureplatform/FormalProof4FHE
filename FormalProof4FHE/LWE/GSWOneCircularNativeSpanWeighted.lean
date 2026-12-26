import FormalProof4FHE.LWE.GSWOneCircularNativeSpanQueries

/-! # Secret-dependent message laws with bounded collision probability -/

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

local notation "uniformView" => GSWOneCircular.ideal (native k) N pub

noncomputable def change (d : offer) (s t : Ks) :=
  observe k d s t - observe k d s (blank k)

noncomputable def rowError (hk : atRoot k ≤ k) (d : offer) (s : Ks) :=
  Finset.univ.sup' Finset.univ_nonempty fun t ↦ |change k d s t - center k hk d s t|

theorem rowError_le {m : ℕ} {ε δ : ℝ}
    (hk : atRoot k ≤ k) (h : NativeRounds.Transfer k hk m ε)
    (d : offer) (hd : Mixture S d m)
    (hv : ∀ t, (𝔼 s, |observe k d s t - Extrapolate.score uniformView d|) ≤ δ) :
    (𝔼 s, rowError k hk d s) ≤ ε + δ + (ε + δ) := by
  have he (s : Ks) : ∃ t, rowError k hk d s = |change k d s t - center k hk d s t| := by
    obtain ⟨t,_,ht⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun t ↦ |change k d s t - center k hk d s t|)
    exact ⟨t,ht⟩
  choose u hu using he
  simp_rw [hu]
  exact difference_map k hk h d hd hv u

theorem change_bound (hk : atRoot k ≤ k) (d : offer) (s t : Ks) :
    |change k d s t| ≤ rowError k hk d s + |center k hk d s t| := by
  have h : |change k d s t - center k hk d s t| ≤ rowError k hk d s :=
    Finset.le_sup' (fun t ↦ |change k d s t - center k hk d s t|) (Finset.mem_univ t)
  have hu := abs_sub_le (change k d s t) (center k hk d s t) 0
  simp only [sub_zero] at hu
  exact hu.trans (add_le_add h le_rfl)

/-- Each row may be an arbitrary subprobability law. Its squared entries
sum to the chance of two independent drawings giving the same message. -/
def Spread (K : Kernel) :=
  (∀ s t, 0 ≤ K s t) ∧ (∀ s, ∑ t, K s t ≤ 1) ∧ mass K ≤ NativeHints.budget k

noncomputable def weightedGap (d : offer) (K : Kernel) :=
  𝔼 s, ∑ t, K s t * |change k d s t|

attribute [local irreducible] center in
theorem absolute_center (hk : atRoot k ≤ k) (hs : (k+1)^5 ≤ remaining k)
    (d : offer) (K : Kernel) (hm : mass K ≤ NativeHints.budget k) :
    (𝔼 s, ∑ t, K s t * |center k hk d s t|) ≤ NativeHints.loss k := by
  let L := fun s t ↦ if 0 ≤ center k hk d s t then K s t else - K s t
  have hl : mass L = mass K := by simp [mass,L,ite_pow]
  have he (s t : Ks) : K s t * |center k hk d s t| = L s t * center k hk d s t := by
    unfold L
    split
    next h => rw [abs_of_nonneg h]
    next h => rw [abs_of_neg (not_le.mp h),mul_neg,neg_mul]
  simp_rw [he]
  refine (le_abs_self (average k hk d L)).trans ?_
  apply Real.le_sqrt (abs_nonneg _) (by positivity) |>.mpr
  rw [sq_abs]
  exact (average_bound k hk d L).trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hl.le.trans hm) (Nat.cast_nonneg _)) (by positivity)).trans
      (budget_le k hs))

theorem weighted_le (hk : atRoot k ≤ k) (hs : (k+1)^5 ≤ remaining k) (d : offer)
    (K : Kernel) (hK : Spread k K) :
    weightedGap k d K ≤ (𝔼 s, rowError k hk d s) + NativeHints.loss k := by
  refine le_trans ?_ (add_le_add le_rfl (absolute_center k hk hs d K hK.2.2))
  rw [weightedGap,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  refine le_trans (Finset.sum_le_sum fun t _ ↦
    mul_le_mul_of_nonneg_left (change_bound k hk d s t) (hK.1 s t)) ?_
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul]
  apply add_le_add_left
  have hp : 0 ≤ rowError k hk d s :=
    (abs_nonneg _).trans (Finset.le_sup' (fun t ↦ |change k d s t - center k hk d s t|)
      (Finset.mem_univ s))
  exact mul_le_of_le_one_left hp (hK.2.1 s)

theorem weighted_security (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ d : ViewObserver i,
      Mixture (StoredParity.Circuit.wires i) d (P.eval i) →
        ∀ K, Spread i K → weightedGap i d K ≤ ε i := by
  obtain ⟨ε,he,hu⟩ := NativeAux.transfer hl P
  obtain ⟨δ,hδ,hm⟩ := uniform_labels hl P
  have hw := negligible_ofReal_add he hδ
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add hw hw) loss_small,?_⟩
  filter_upwards [smaller,space,hu,hm] with i hi hs ht ha
  intro d hd K hK
  exact (weighted_le i hi hs _ _ hK).trans
    (add_le_add (rowError_le i hi (ht hi) d hd (ha d hd)) le_rfl)

end FormalProof4FHE.LWE.GSWOneCircular.NativeSpan
