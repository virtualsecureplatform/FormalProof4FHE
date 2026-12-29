import FormalProof4FHE.LWE.GSWOneCircularIntervalFifteenSecurity
import FormalProof4FHE.LWE.GSWOneCircularTransversalSecurity

/-! # Choosing active positions from an unconditioned uniform binary secret -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ActiveSet
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open NativePublic (run)
open NativeParity (offset offset_run)
open OuterLWE (value Close)
open IntervalCover (noise)
open IntervalDepth (law real_law zero_law)
open NativeWord (ones penalty penalty_le penalty_large)
open NativeSpread (negBits)
open FreeSet (aux amount)
open DigitSlice (Observers)
open IntervalFifteen (center remainder offset_center price)

/-! ## Moving the chosen one bits to a common affine center -/

section

variable {n : ℕ} (m : ℕ)
local notation "Ks" => Bits n
local notation "Cells" => Finset (Fin n)
local notation "All" => Finset (Finset (Fin n))

def zeros (s : Ks) : Cells := ones (negBits n s)
def picks (s : Ks) : All := (ones s).powersetCard m
def holes (t : Ks) : All := (zeros t).powersetCard m
abbrev eligible (h : ℕ) (s : Ks) := m ≤ (ones s).card ∧ h ≤ (zeros s).card

theorem zeros_eq (s : Ks) : zeros s = (ones s)ᶜ := by
  ext i
  simp [zeros,ones,negBits]

theorem partition (s : Ks) : (zeros s).card = n-(ones s).card := by
  rw [zeros_eq,Finset.card_compl,Fintype.card_fin]

theorem flip_iff (t : Ks) (A : Cells) :
    A ∈ picks m (FreeSet.move A t) ↔ A ∈ holes m t := by
  have he : A ⊆ ones (FreeSet.move A t) ↔ A ⊆ zeros t := by
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    simp [zeros,ones,FreeSet.move,FreshSphere.flip,hi,negBits]
  simp only [picks,holes,Finset.mem_powersetCard,he]

theorem extend (t : Ks) (A : Cells) (h : A ∈ holes m t) :
    (ones (FreeSet.move A t)).card = (ones t).card + m := by
  obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp h
  rw [zeros_eq] at hs
  have he : ones (FreeSet.move A t) = ones t ∪ A := by
    ext i
    by_cases hi : i ∈ A
    · have hn := Finset.mem_compl.mp (hs hi)
      simp [ones] at hn
      simp [ones,FreeSet.move,FreshSphere.flip,hi,hn]
    simp [ones,FreeSet.move,FreshSphere.flip,hi]
  rw [he,Finset.card_union_of_disjoint, hc]
  exact Finset.disjoint_left.mpr fun _ hi ha ↦ Finset.mem_compl.mp (hs ha) hi

theorem eligible_iff (h : ℕ) (t : Ks) (A : Cells) (ha : A ∈ holes m t) :
    eligible m h (FreeSet.move A t) ↔ h ≤ n-((ones t).card + m) := by
  rw [eligible,partition,extend m t A ha]
  simp

end

/-! ## Averaging over active coordinates at a uniform secret -/

section

variable {n : ℕ} (m : ℕ)
local notation "Ks" => Bits n
local notation "Cells" => Finset (Fin n)
local notation "All" => Finset (Finset (Fin n))

theorem distribute (U : Ks → All) (f : Ks → Cells → ℝ) :
    (𝔼 s, ∑ A ∈ U s, f s A) = ∑ A, 𝔼 s, if A ∈ U s then f s A else 0 := by
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  simp

theorem exchange (h : ℕ) (f : Ks → Cells → ℝ) :
    (𝔼 s, if eligible m h s then 𝔼 A ∈ picks m s, f s A else 0) =
    𝔼 t, if h ≤ n-((ones t).card + m) then
      (∑ A ∈ holes m t, f (FreeSet.move A t) A) / ((ones t).card + m).choose m else 0 := by
  let l (s : Ks) (A : Cells) :=
    if eligible m h s then f s A / (ones s).card.choose m else 0
  let r (t : Ks) (A : Cells) :=
    if h ≤ n-((ones t).card+m) then f (FreeSet.move A t) A / ((ones t).card + m).choose m else 0
  calc
    _ = 𝔼 s, ∑ A ∈ picks m s, l s A := by
      refine Finset.expect_congr rfl fun s _ ↦ ?_
      by_cases he : eligible m h s
      · simp [l,picks,Finset.expect_eq_sum_div_card,Finset.sum_div]
      simp [l,he]
    _ = 𝔼 t, ∑ A ∈ holes m t, r t A := by
      rw [distribute,distribute]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      symm
      refine Fintype.expect_equiv (FreeSet.move A) _ _ fun t ↦ ?_
      simp only [flip_iff]
      by_cases ha : A ∈ holes m t
      · simp only [ha,ite_true,l,r,eligible_iff m h t A ha,extend m t A ha]
      simp [ha]
    _ = _ := by
      refine Finset.expect_congr rfl fun t _ ↦ ?_
      by_cases ht : h ≤ n-((ones t).card + m) <;> simp [r,ht,Finset.sum_div]

theorem average (h : ℕ) (f : Ks → Cells → ℝ) {δ : ℝ} (hd : 0 ≤ δ)
    (hf : ∀ t : Ks, h ≤ n-((ones t).card + m) →
      (𝔼 A ∈ holes m t, f (FreeSet.move A t) A) ≤ δ) :
    (𝔼 s, if eligible m h s then 𝔼 A ∈ picks m s, f s A else 0) ≤ δ := by
  have hb : (𝔼 s, if eligible m h s then 𝔼 A ∈ picks m s, (f s A - δ) else -δ) ≤ 0 := by
    have ht := exchange m h (fun s A ↦ f s A - δ)
    refine le_trans (Finset.expect_le_expect (fun s _ ↦ ?_)) (ht.le.trans ?_)
    · by_cases he : eligible m h s
      · rw [ite_eq_left he,ite_eq_left he]
      rw [ite_eq_right he,ite_eq_right he]
      exact neg_nonpos.mpr hd
    refine Finset.expect_le Finset.univ_nonempty fun t _ ↦ ?_
    split
    next hh =>
      refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
      rcases (holes m t).eq_empty_or_nonempty with he|he
      · simp [he]
      have hc : 0 < ((holes m t).card:ℝ) := by exact_mod_cast Finset.card_pos.mpr he
      have hx : (𝔼 A ∈ holes m t, (f (FreeSet.move A t) A - δ)) ≤ 0 := by
        rw [Finset.expect_sub_distrib,Finset.expect_const he]
        exact sub_nonpos.mpr (hf t hh)
      rw [Finset.expect_eq_sum_div_card] at hx
      simpa only [zero_mul] using (div_le_iff₀ hc).mp hx
    exact le_rfl
  rw [← sub_nonpos,← Finset.expect_const (ι := Ks) Finset.univ_nonempty δ,
    ← Finset.expect_sub_distrib]
  refine le_trans (Finset.expect_le_expect fun s _ ↦ ?_) hb
  by_cases he : eligible m h s
  · have hn : (picks m s).Nonempty := Finset.powersetCard_nonempty.mpr he.1
    rw [ite_eq_left he,ite_eq_left he,Finset.expect_sub_distrib,Finset.expect_const hn]
  rw [ite_eq_right he,ite_eq_right he,zero_sub]

noncomputable def collect (h : ℕ) (f : Ks → Cells → ℝ) (s : Ks) :=
  if eligible m h s then 𝔼 A ∈ picks m s, f s A else f s ∅

theorem cost (h : ℕ) (f : Ks → Cells → ℝ) (hu : ∀ s, f s ∅ ≤ 1) {δ : ℝ} (hd : 0 ≤ δ)
    (hf : ∀ t : Ks, h ≤ n-((ones t).card + m) →
      (𝔼 A ∈ holes m t, f (FreeSet.move A t) A) ≤ δ) {k : ℕ}
    (hm : m ≤ h) (hk : 3*(h+k) ≤ n) :
    (𝔼 s, collect m h f s) ≤ δ + ((1/2:ℝ)^k + (1/2:ℝ)^k) := by
  have h₁ := penalty_le hk
  have h₂ : (𝔼 s, penalty h (negBits n s)) ≤ (1/2:ℝ)^k :=
    (Fintype.expect_equiv (negBits n) _ (penalty h) (fun _ ↦ rfl)).le.trans h₁
  refine le_trans ?_ (add_le_add (average m h f hd hf) (add_le_add h₁ h₂))
  rw [← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  have hu₁ : 0 ≤ penalty h s := by unfold penalty; positivity
  have hu₂ : 0 ≤ penalty h (negBits n s) := by unfold penalty; positivity
  unfold collect
  split
  · exact le_add_of_nonneg_right (add_nonneg hu₁ hu₂)
  next hh =>
    rw [zero_add]
    refine (hu s).trans ?_
    by_cases hp : (ones s).card ≤ h
    · exact (penalty_large s hp).trans (le_add_of_nonneg_right hu₂)
    have hx : (zeros s).card ≤ h := le_of_not_ge fun hl ↦ hh ⟨by omega,hl⟩
    exact (penalty_large (negBits n s) hx).trans (le_add_of_nonneg_left hu₁)

end

end FormalProof4FHE.LWE.GSWOneCircular.ActiveSet
