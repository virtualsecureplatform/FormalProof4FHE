import FormalProof4FHE.LWE.GSWOneCircularPlantedMasksEnergy
import FormalProof4FHE.LWE.GSWOneCircularNativeAuxDraw

/-! # Alternative binary openings with one prescribed bit -/

open Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ProjectionFibers
open GSWSelfKey Prediction RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open LeftoverHash (binarySubsetSum)
open PlantedMasks (pulse blend blend_energy)

/-! ## Many binary openings at a prescribed projection -/

section

variable {n u : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
local notation "X" => Bits n
local notation "Rows" => Fin n → G
local notation "K" => (Fintype.card G : ℝ)

noncomputable def collisions (s : X) (U : Finset X) (C : Rows) :=
  U.filter fun t ↦ binarySubsetSum C t = binarySubsetSum C s

theorem centered (s : X) (U : Finset X) (hs : s ∉ U) (C : Rows) :
    blend s (fun t ↦ flag (t ∈ U)) C = K * (collisions s U C).card - U.card := by
  have ht (t) (ht : t ∈ U) : pulse s t C =
      K * flag (binarySubsetSum C t = binarySubsetSum C s) - 1 := by
    rw [PlantedMasks.pulse,ite_eq_right (show s ≠ t by rintro rfl; contradiction)]
  rw [PlantedMasks.blend]
  simp only [flag,ite_mul,one_mul,zero_mul,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  rw [Finset.sum_congr rfl ht,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp only [flag,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,collisions]

theorem variance (s : X) (U : Finset X) (hs : s ∉ U) :
    (𝔼 C : Rows, (K * (collisions s U C).card - U.card)^2) ≤ K * U.card := by
  have h := blend_energy (G := G) s (fun t ↦ flag (t ∈ U))
  have he (t) : flag (t ∈ U)^2 = flag (t ∈ U) := by unfold flag; split <;> norm_num
  simp only [centered s U hs,he] at h
  have hf : (∑ t, flag (t ∈ U)) = (U.card : ℝ) := by
    calc
      _ = ∑ _ ∈ U, (1 : ℝ) := by
        rw [← Finset.univ_inter U,← Finset.filter_mem_eq_inter,Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro t _
        by_cases hy : t ∈ U <;> simp [flag,hy]
      _ = _ := by simp
  rw [hf] at h
  exact h

theorem scarce (s : X) (U : Finset X) (hs : s ∉ U)
    (ht : Fintype.card G * 2^u * 2 ≤ U.card) :
    (𝔼 C : Rows, flag ((collisions s U C).card < 2^u)) ≤ 4*K/U.card := by
  have hp : 0 < (U.card:ℝ) := by exact_mod_cast lt_of_lt_of_le (by positivity) ht
  apply le_of_mul_le_mul_right _ (show 0 < (U.card:ℝ) by positivity)
  rw [div_mul_cancel₀ _ hp.ne']
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc,Finset.expect_mul,mul_assoc]
  refine le_trans (b := 4 * (𝔼 C : Rows, (K * (collisions s U C).card - U.card)^2)) ?_
    (mul_le_mul_of_nonneg_left (variance s U hs) (by norm_num))
  rw [Finset.mul_expect]
  apply Finset.expect_le_expect
  intro C _
  unfold flag
  split
  · rw [one_mul]
    have hc : K * (collisions s U C).card * 2 ≤ (U.card:ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_right 2
        (Nat.mul_le_mul_left (Fintype.card G) (le_of_lt ‹_›))).trans ht
    have hn : 0 ≤ K * (collisions s U C).card := by positivity
    nlinarith [mul_nonneg hn (sub_nonneg.mpr hc)]
  rw [zero_mul]
  positivity

end

/-! ## Prescribing the opposite bit in a short projection -/

section

variable {n : ℕ}
noncomputable def opposite (s : Bits n) (p : Fin n) :=
  Finset.univ.filter fun t : Bits n ↦ t p ≠ s p

theorem halves (s : Bits n) (p : Fin n) :
    (opposite s p).card = 2^(n-1) := by
  let L := fun t : Bits n ↦ t p ≠ s p
  let f := fun (t : Bits n) i ↦ !(t i)
  have hi : Function.Involutive f := by intro x; funext i; simp [f]
  have he (t) : ¬L (f t) ↔ L t := by
    unfold L f
    cases t p <;> cases s p <;> decide
  have ha : (Finset.univ.filter L).card =
      (Finset.univ.filter fun t ↦ ¬ L t).card := by
    apply Finset.card_bij (fun t _ ↦ f t)
    · exact fun t h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,(he t).mpr
        (Finset.mem_filter.mp h).2⟩
    · exact fun _ _ _ _ h ↦ hi.injective h
    intro t ht
    refine ⟨f t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(he _).mp ?_⟩,hi _⟩
    rw [hi t]
    exact (Finset.mem_filter.mp ht).2
  have hn : 0 < n := Fin.pos p
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) L
  rw [← ha,Finset.card_univ] at hc
  have hf : Fintype.card (Bits n) = 2^(n-1) + 2^(n-1) := by
    simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,← mul_two,← pow_succ,
      Nat.sub_add_cancel hn]
  change (Finset.univ.filter L).card = _
  omega

end

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "im" => HelperEntropy.Image k
local notation "bits" => NativeAux.bits k
local notation "Half" => (1/2:ℝ)^k
local notation "Pmat" => HelperEntropy.Projection k

def depth (i : ℕ) := dimension i - (NativeAux.bits i + 2)

noncomputable def pool (s : Ks) (p : Fin N) (C : Pmat) :=
  (opposite s p).filter fun t ↦ binaryEmbed t ᵥ* C = binaryEmbed s ᵥ* C

theorem member (s t : Ks) (p : Fin N) (C : Pmat) :
    t ∈ pool k s p C ↔ t p ≠ s p ∧ binaryEmbed t ᵥ* C = binaryEmbed s ᵥ* C := by
  simp [pool,opposite]

theorem as_set (s : Ks) (p : Fin N) (C : Fin N → im) :
    pool k s p (Matrix.of C) = collisions s (opposite s p) C := by
  simp only [pool,collisions,HelperEntropy.subset_eq]

def Room (i : ℕ) := NativeAux.bits i + i + 3 ≤ dimension i

theorem room : ∀ᶠ i in atTop, Room i := by
  filter_upwards [HelperEntropy.half_space,eventually_ge_atTop 2] with i hi hj
  unfold Room NativeAux.bits
  rw [dim_formula i]
  omega

theorem full_rate (c : ℕ) : ∀ᶠ i in atTop, c*(dimension i-depth i) ≤ dimension i := by
  filter_upwards [HelperEntropy.projection_space c,eventually_ge_atTop 1] with i hi hj
  have hb : dimension i-depth i ≤ NativeAux.bits i+(2*i+1) := by unfold depth; omega
  exact (Nat.mul_le_mul_left _ hb).trans (hi.trans
    (by rw [dim_formula]; omega))

theorem abundant (hr : Room k) (s : Ks) (p : Fin N) :
    (𝔼 C : Pmat, flag ((pool k s p C).card < 2^depth k)) ≤ Half := by
  have hx : s ∉ opposite s p := by simp [opposite]
  have hs : Fintype.card (im) * 2^depth k * 2 ≤ (opposite s p).card := by
    rw [NativeAux.image_card,halves,← pow_add,← pow_succ]
    apply Nat.pow_le_pow_right (by decide)
    unfold depth
    unfold Room at hr
    omega
  have he := Fintype.expect_equiv (Matrix.of : (Fin N → im) ≃ Pmat)
    (fun C ↦ flag ((collisions s (opposite s p) C).card < 2^depth k))
    (fun C ↦ flag ((pool k s p C).card < 2^depth k)) (by intro C; rw [as_set])
  rw [← he]
  refine (scarce s _ hx hs).trans ?_
  rw [NativeAux.image_card,halves,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,show (4:ℝ) = 2^2 by norm_num,
    ← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by unfold Room at hr; omega)

end

end FormalProof4FHE.LWE.GSWOneCircular.ProjectionFibers
