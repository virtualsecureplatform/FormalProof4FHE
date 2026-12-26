import FormalProof4FHE.LWE.GSWOneCircularPlantedMasksIdentify

/-! # How much planting two rows can change a nonnegative average -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PlantedMasks
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy
open BoundedMoment
open StoredParity.Circuit
open GSWMixedStoredView
open Mini.Remix
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWStoredSecurityView
open IntervalCover.Circuit.Gates.Decode
variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => dimension (atRoot k)

open LeftoverHash (binarySubsetSum)
variable (π : Split k)

local notation "T" => Mask k
local notation "Obs" => HelperEntropy.Observation k
local notation "Noise" => ProbComp.sampleIID (count k) (fresh k)

theorem single_density {I G : Type} [Fintype I] [LinearOrder I] [AddCommGroup G] [Fintype G]
    (x y : I → Bool) (F : (I → G) → ℝ) (hf : ∀ A, 0 ≤ F A) :
    (𝔼 A, F (force A x y)) ≤ (Fintype.card G:ℝ) * (𝔼 A, F A) := by
  by_cases h : x ≠ y
  · rw [← force_mean x y h]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine Finset.expect_le_expect fun A _ ↦ ?_
    unfold flag
    split <;> simp [hf]
  simp only [force,dite_eq_right h]
  exact le_mul_of_one_le_left (Finset.expect_nonneg fun A _ ↦ hf A)
    (by exact_mod_cast Fintype.card_pos (α := G))

theorem joint_density (x y : PairHalf k) (F : Projection k → ℝ) (hf : ∀ C, 0 ≤ F C) :
    (𝔼 C, F (plantedRows k π C x y)) ≤ (Fintype.card (Image k × Image k) : ℝ) *
      (𝔼 C, F C) := by
  let e := splitRows k π
  have hm (f : Projection k → ℝ) :
      (𝔼 C, f C) = 𝔼 A, 𝔼 B, f (e.symm (A,B)) := by
    have h := Fintype.expect_equiv e.symm (fun t ↦ f (e.symm t)) f (fun _ ↦ rfl)
    rw [← Finset.univ_product_univ,Finset.expect_product] at h
    exact h.symm
  rw [hm,hm F,Fintype.card_prod,Nat.cast_mul,mul_assoc,Finset.mul_expect]
  have ha := single_density x.1 y.1
    (fun A : RowsHalf k ↦ 𝔼 B : RowsHalf k, F (e.symm (A,force B x.2 y.2)))
    (fun _ ↦ Finset.expect_nonneg fun _ _ ↦ hf _)
  refine le_trans ?_ (ha.trans ?_)
  · simp only [plantedRows,e,Equiv.apply_symm_apply,le_refl]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact Finset.expect_le_expect fun A _ ↦ single_density x.2 y.2
    (fun B : RowsHalf k ↦ F (e.symm (A,B))) (fun _ ↦ hf _)

def capacity (j : ℕ) :=
  dimension j - (2 * (width (atRoot j) * dimension (atRoot j)) + j)

theorem enough : ∀ᶠ j in atTop, 2 * (width (atRoot j) * dimension (atRoot j)) + j ≤
    dimension j := by
  filter_upwards [half_space] with j hj
  rw [dim_formula j]
  omega

theorem capacity_bound (hk : 2 * (width (atRoot k) * D) + k ≤ N) :
    (Fintype.card (Image k × Image k):ℝ) *
      ((2^capacity k:ℝ)/Fintype.card (PairHalf k)) ≤ (1/2:ℝ)^k := by
  have hb : Fintype.card (Image k × Image k) * 2^capacity k * 2^k =
      Fintype.card (PairHalf k) := by
    simp only [Fintype.card_prod,Image,PairHalf,Half,Bits,Fintype.card_fun,Fintype.card_fin,
      ZMod.card,Fintype.card_bool,show modulus (atRoot k) = 2^width (atRoot k) by
        unfold modulus; rfl,← pow_mul,← pow_add]
    congr 1
    rw [capacity]
    rw [dim_formula k] at hk ⊢
    unfold blockDim
    omega
  rw [← mul_div_assoc,div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast hb.le

/-! ## Tests with few accepted alternative openings -/

section

variable (F : Probe k) (x y : PairHalf k)
def Sparse (j : ℕ) (g : Probe j) :=
  ∀ a X, (Finset.univ.filter (fun b ↦ g a b X = true)).card ≤ 2^capacity j

noncomputable def density (j : ℕ) := (2^capacity j : ℝ) / Fintype.card (PairHalf j)

theorem sparse_mean (h : Sparse k F) (X : Obs) :
    (𝔼 b, flag (F x b X = true)) ≤ density k := by
  rw [Fintype.expect_eq_sum_div_card,density]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he (P : PairHalf k → Prop) :
      (∑ t, flag (P t)) = ((Finset.univ.filter P).card : ℝ) := by
    simp only [flag,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [he]
  have ht := (Nat.cast_le (α := ℝ)).mpr (h x X)
  rw [Nat.cast_pow,Nat.cast_ofNat] at ht
  refine le_trans ?_ ht
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro b hb
  simpa only [Finset.mem_filter] using hb

noncomputable def direct (A : T) := value k (F x y) (assemble k π x) A A

theorem direct_positive (A : T) : 0 ≤ direct k π F x y A := by
  refine (expectation_const (blur k) 0).symm.le.trans (Span.mono_E _ fun Z ↦ ?_)
  refine (expectation_const Noise 0).symm.le.trans (Span.mono_E _ fun e ↦ ?_)
  unfold flag
  split <;> norm_num

theorem direct_mean (h : Sparse k F) (A : T) :
    (𝔼 b, direct k π F x b A) ≤ density k := by
  unfold direct value
  rw [← HelperEntropy.exchange]
  refine (Span.mono_E _ (g := fun _ ↦ density k) ?_).trans_eq (expectation_const _ _)
  intro Z
  rw [← HelperEntropy.exchange]
  exact (Span.mono_E _ (fun _ ↦ sparse_mean k F x h _)).trans_eq (expectation_const _ _)

theorem planted_sparse (h : Sparse k F)
    (hk : 2 * (width (atRoot k) * D) + k ≤ N) (A : Projection k → T) :
    (𝔼 b, 𝔼 C, direct k π F x b (A (plantedRows k π C x b))) ≤ (1/2:ℝ)^k := by
  have hm (b : PairHalf k) := joint_density k π x b
    (fun C ↦ direct k π F x b (A C)) (fun _ ↦ direct_positive _ _ _ _ _ _)
  refine (Finset.expect_le_expect fun b _ ↦ hm b).trans ?_
  rw [← Finset.mul_expect,Finset.expect_comm]
  refine le_trans ?_ (capacity_bound k hk)
  exact mul_le_mul_of_nonneg_left (Finset.expect_le Finset.univ_nonempty
    fun C _ ↦ direct_mean k π F x h (A C)) (Nat.cast_nonneg _)

end

/-! ## The other opening remains hidden against sparse tests -/

section

variable (F : Probe k)
noncomputable def cost (j : ℕ) := fee j + (dimension j:ℝ) * fee j

theorem cost_small : negligible (fun j ↦ ENNReal.ofReal (cost j)) :=
  negligible_ofReal_add fee_small scaled_small

theorem onMask_le (x y : PairHalf k) (X : T × T) (h : Bounded k X.2 (smallBound k)) :
    onMask k π x y F (X.1+X.2) ≤ onMask k π x y F X.1 + cost k := by
  let P := plant k π x y
  let G := F x y
  let s := assemble k π x
  have he := plant_bound k π X.2 x y _ h
  have ha := shift_body k G s (P X.1 + P X.2) (P X.1) (P X.2) he
  have hb := shift_mask k G s (P X.1) (P X.1) (P X.2) he
  simp only [onMask,plant_add]
  exact sub_le_iff_le_add'.mp (abs_le.mp ((abs_sub_le _ _ _).trans (add_le_add ha hb))).2

theorem raw_sparse (hk : atRoot k ≤ k)
    (hn : 2 * (width (atRoot k) * D) + k ≤ N) (hs : Sparse k F) (x : PairHalf k) :
    expectation (drawPair k hk) (fun X ↦ 𝔼 b, onMask k π x b F X.1) ≤ (1/2:ℝ)^k := by
  simp only [drawPair,Span.bind_E,expectation_pure,expectation_const,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  refine Finset.expect_le Finset.univ_nonempty fun h _ ↦
    Finset.expect_le Finset.univ_nonempty fun H _ ↦ ?_
  rw [Finset.expect_comm]
  have he := planted_sparse k π F x hs hn (clean k hk h H)
  simp only [clean_plant] at he
  exact he

theorem structured_sparse (hk : atRoot k ≤ k)
    (hn : 2 * (width (atRoot k) * D) + k ≤ N) (hs : Sparse k F) :
    structured k π F hk ≤ (1/2:ℝ)^k + cost k := by
  refine Finset.expect_le Finset.univ_nonempty fun x _ ↦ ?_
  rw [← HelperEntropy.exchange]
  refine le_trans ?_ (add_le_add_left (raw_sparse k π F hk hn hs x) _)
  rw [← expectation_const (drawPair k hk) (cost k),← expectation_add]
  apply Roll.Wet.supported
  intro X hx
  rw [← Finset.expect_const (ι := PairHalf k) Finset.univ_nonempty (cost k),
    ← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun b _ ↦ onMask_le k π F x b X (small_support k hk X hx)

/-- The anchor is public. A test may depend on both proposed openings,
including the entire alternative opening. Only the number of alternatives
it accepts for any one observation is bounded. -/
theorem sparse (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (S : Split i) (G : Probe i),
        FitsProbe i G (P.eval i) → Sparse i G → probeScore i S G ≤ ε i := by
  obtain ⟨ε,he,h⟩ := real_gap hl P
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add
    DiscreteGaussianTail.half_pow_negligible cost_small) he,?_⟩
  filter_upwards [smaller,enough,h] with j hj hn hh
  intro S G hg hs
  exact (sub_le_iff_le_add'.mp (abs_le.mp (hh hj S G hg)).2).trans
    (add_le_add_left (structured_sparse j S G hj hn hs) _)

end

end FormalProof4FHE.LWE.GSWOneCircular.PlantedMasks
