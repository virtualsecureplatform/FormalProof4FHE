import FormalProof4FHE.LWE.GSWOneCircularSwitchAverage

/-! # A linear cutoff in edge distance from an arbitrary graph -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Layers.Paired.Averaged.Distance
open Restriction Prediction Extrapolate Interaction
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Internal.Shuffle (rounds)

variable {k : ℕ}

theorem injective {n : ℕ} : Function.Injective (edgesOf (n := n)) := by
  intro x y h
  funext u
  have he := Finset.ext_iff.mp h u
  simpa [edgesOf] using he

theorem count (h : ℕ) (hk : 8 ≤ k+1) :
    ((Finset.univ.filter (fun z : Flags (dimension k) ↦ (edgesOf z).card ≤ h)).card : ℝ)
      ≤ (((k+1:ℕ) : ℝ)^12)^h := by
  let S := Finset.univ.filter (fun z : Flags (dimension k) ↦ (edgesOf z).card ≤ h)
  have hs : S.image edgesOf ⊆ Internal.Shuffle.small ((dimension k).choose 2) h := by
    intro A ha
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2⟩
  have hn : dimension k ≤ 2*(k+1)^5 := by
    rw [← Interaction.size,sourceDimension,scale]
    exact le_of_eq (by ring)
  have hu : (dimension k).choose 2 + 1 ≤ (k+1)^12 := by
    have h₁ := (Nat.choose_le_pow (dimension k) 2).trans (Nat.pow_le_pow_left hn 2)
    have h₂ : 10*(k+1)^10 ≤ (k+1)^12 := by
      rw [show 12 = 2+10 from rfl, pow_add]
      exact Nat.mul_le_mul_right _ (by nlinarith)
    rw [mul_pow,← pow_mul,show 5*2 = 10 by decide] at h₁
    have h₃ : 1 ≤ (k+1)^10 := Nat.one_le_pow _ _ (Nat.succ_pos k)
    omega
  have hc := (Finset.card_le_card hs).trans (Internal.Shuffle.small_card _ _)
  rw [Finset.card_image_of_injective _ injective] at hc
  exact_mod_cast hc.trans (Nat.pow_le_pow_left hu h)

theorem decay (c : ℕ) (hk : 8 ≤ k+1) (hc : c^2 ≤ k+1)
    (z : Flags (dimension k)) (hz : (edgesOf z).card ≤ c*(k+1)) :
    |factorMean k z|^rounds c ≤
      1 / (((k+1:ℕ) : ℝ)^12)^(c*(k+1)) * (1/2:ℝ)^(k+1) := by
  have hu := Internal.Shuffle.linear_cap (k+1) c (edgesOf z) hk hc hz
  have hw := cap (by omega : 2 ≤ k+1) z
  have hp : |factorMean k z| ≤ 1 := hw.trans (min_le_left _ _)
  exact Internal.Shuffle.power_decay (k+1) c _ (abs_nonneg _) hk
    ((mul_le_mul_of_nonneg_right ((pow_le_of_le_one (abs_nonneg _) hp (by decide : 2 ≠ 0)).trans hw)
      (by positivity)).trans hu)

theorem bounded (D : ViewObserver k) (x z : Flags (dimension k)) :
    |shiftedCoeff k D x z| ≤ 1 := by
  have h (X : ProbComp Bool) : Pr[= true | X].toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one).trans_eq ENNReal.toReal_one
  unfold shiftedCoeff coefficient
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun a _ ↦ ?_)
  have hu : |(Parity.walsh (Parity.combine x z) a : ℝ)| = 1 := by
    rcases Parity.unit (Parity.combine x z) a with hu|hu <;> simp [hu]
  rw [abs_mul,hu,one_mul]
  unfold edgeGap score
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans (h _),
    (sub_le_self _ ENNReal.toReal_nonneg).trans (h _)⟩

noncomputable def far (c : ℕ) (D : ViewObserver k) (x : Flags (dimension k)) :=
  ∑ z ∈ Finset.univ.filter (fun z : Flags (dimension k) ↦ c*(k+1) < (edgesOf z).card),
    power k (shiftedCoeff k D x) (rounds c) z

theorem truncate (c : ℕ) (hk : 8 ≤ k+1) (hc : c^2 ≤ k+1)
    (D : ViewObserver k) (x : Flags (dimension k)) :
    |transform (power k (shiftedCoeff k D x) (rounds c)) Parity.emptyBits - far c D x| ≤
      (1/2:ℝ)^(k+1) := by
  have he (f : Flags (dimension k) → ℝ) :
      transform f Parity.emptyBits = ∑ z, f z := by
    simp [transform,Parity.walsh,Parity.emptyBits,Parity.bitSign]
  rw [he]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun z ↦ (edgesOf z).card ≤ c*(k+1))]
  simp only [not_le,far,add_sub_cancel_right]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let M := (((k+1:ℕ) : ℝ)^12)^(c*(k+1))
  let B := 1/M * (1/2:ℝ)^(k+1)
  refine (Finset.sum_le_sum (g := fun _ ↦ B) fun z hz ↦ ?_).trans ?_
  · rw [power,abs_mul,abs_pow]
    exact (mul_le_of_le_one_left (by positivity) (bounded D x z)).trans
      (decay c hk hc z (Finset.mem_filter.mp hz).2)
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (count _ hk) (by unfold B M; positivity)).trans ?_
  change M * (1/M * _) ≤ _
  rw [← mul_assoc,mul_one_div_cancel (by unfold M; positivity),one_mul]

theorem approximation {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P) (c : ℕ)
    (x : ∀ k, Flags (dimension k)) :
    negligible (fun k ↦ ENNReal.ofReal
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
        abs (far c (D k) (x k))|) := by
  obtain ⟨ε,hε,h⟩ := Averaged.uniform hl D hd (rounds c)
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add hε DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [Filter.eventually_ge_atTop (max 8 (c^2))] with k hk
  have he := h k (x k) Parity.emptyBits
  rw [transformed] at he
  have hz : Parity.walsh Parity.emptyBits (x k) = 1 := by
    simp [Parity.walsh,Parity.emptyBits,Parity.bitSign]
  rw [hz,Int.cast_one,one_mul] at he
  rw [← origin_sum,origin_value]
  apply ENNReal.ofReal_le_ofReal
  exact ((abs_abs_sub_abs_le _ _).trans (abs_sub_le _ _ _)).trans
    (add_le_add he ((truncate c (by omega) (by omega) (D k) (x k)).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k))))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Layers.Paired.Averaged.Distance
