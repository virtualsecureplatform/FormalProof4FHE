import FormalProof4FHE.LWE.GSWOneCircularPlantedMasksEnergy

/-! # A squared deviation bound for every binary subset sum -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeHints
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy

open LeftoverHash (binarySubsetSum)
variable {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
local notation "A" => Fin n → G
local notation "B" => Bits n
local notation "U" => Fin (n+1) → G
local notation "K" => (Fintype.card G:ℝ)

def prepend {X : Type} (z : X) (f : Fin n → X) : Fin (n+1) → X :=
  Fin.cons z f

def mark (l : ℕ) := prepend true (fun _ : Fin l ↦ false)

theorem prepend_injective {X : Type} (z : X) :
    Function.Injective (prepend (n := n) z) := by
  intro a b h
  funext i
  simpa only [prepend,Fin.cons_succ] using congrFun h i.succ

omit [AddCommGroup G] in
theorem separate (F : (U) → ℝ) :
    (𝔼 C, F C) = 𝔼 T : Fin n → G, 𝔼 z, F (prepend z T) := by
  let e := Fin.consEquiv (n := n) (fun _ ↦ G)
  have h := Fintype.expect_equiv e (fun t ↦ F (prepend t.1 t.2)) F (fun _ ↦ rfl)
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm] at h
  exact h.symm

def lift (J : (A) → G → ℝ) (C : U) := J (fun i ↦ C i.succ) (C 0)

omit [AddCommGroup G] [Fintype G] in
theorem lift_prepend (J : (A) → G → ℝ) (T : A) (z : G) :
    lift J (prepend z T) = J T z := by
  simp [lift,prepend]

omit [Fintype G] in
theorem select (T : A) (z : G) (s : B) :
    binarySubsetSum (prepend z T) (prepend false s) = binarySubsetSum T s ∧
      binarySubsetSum (prepend z T) (mark n) = z := by
  simp [binarySubsetSum,mark,prepend,Fin.sum_univ_succ]

noncomputable def deviation (s : B) (J : (A) → G → ℝ) :=
  (𝔼 T, J T (binarySubsetSum T s)) - 𝔼 T, 𝔼 z, J T z

theorem deviation_eq (s : B) (J : (A) → G → ℝ) :
    deviation s J = PlantedMasks.delta (mark n) (prepend false s) (lift J) := by
  have hn : mark n ≠ prepend false s := by
    intro h
    have he := congrFun h 0
    simp [mark,prepend] at he
  rw [PlantedMasks.delta,← force_mean _ _ hn,separate,separate (lift J)]
  simp only [lift_prepend,(select _ _ s).1,(select _ _ s).2]
  rw [Finset.mul_expect]
  apply congrArg (fun z ↦ z - 𝔼 T, 𝔼 b, J T b)
  apply Finset.expect_congr rfl
  intro T _
  rw [Fintype.expect_eq_sum_div_card,mul_div_cancel₀ _ (by positivity)]
  simp [flag]

theorem energy (J : (A) → G → ℝ) (hj : ∀ T z, |J T z| ≤ 1) :
    ∑ s : Bits n, (deviation s J)^2 ≤ K := by
  simp_rw [deviation_eq]
  let f := fun y ↦ (PlantedMasks.delta (mark n) y (lift J))^2
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.image (prepend (n := n) false))) (f := f)
    (fun _ _ _ ↦ sq_nonneg _)
  rw [Finset.sum_image (prepend_injective _).injOn] at h
  exact h.trans (PlantedMasks.total_energy _ _ (fun _ ↦ hj _ _))

/-! ## The short image with arbitrary bounded labels -/

theorem labeled {L : Type} [Fintype L] (label : (B) → L)
    (J : L → (A) → G → ℝ) (hj : ∀ l T z, |J l T z| ≤ 1) :
    (𝔼 s, |deviation s (J (label s))|)^2 ≤ (Fintype.card L:ℝ) * K / 2^n := by
  refine (HelperEntropy.square_mean Finset.univ_nonempty _).trans ?_
  rw [Fintype.expect_eq_sum_div_card]
  simp only [sq_abs,Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,
    Nat.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans (b := ∑ s, ∑ l, (deviation s (J l))^2)
    (Finset.sum_le_sum fun s _ ↦ Finset.single_le_sum
      (f := fun l ↦ (deviation s (J l))^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (label s))) ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun l _ ↦ energy (J l) (hj l))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
open BoundedMoment
open StoredParity.Circuit
open GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWStoredSecurityView
open IntervalCover.Circuit.Gates.Decode
variable (k : ℕ)
local notation "N" => dimension k

open Mini.Remix.Roll.Wet.Public (uniformRate)
local notation "Obs" => HelperEntropy.Observation k
local notation "Ks" => Bits (dimension k)

def budget (j : ℕ) := 2 ^ remaining j
noncomputable def loss (j : ℕ) := Real.sqrt ((1/2:ℝ)^j)

theorem loss_small : negligible (fun j ↦ ENNReal.ofReal (loss j)) := by
  apply SearchFiber.decay_of_square _ (fun _ ↦ Real.sqrt_nonneg _)
  simpa only [loss,Real.sq_sqrt (by positivity : 0 ≤ (1/2:ℝ)^_)] using
    DiscreteGaussianTail.half_pow_negligible

theorem budget_le (h : (k+1)^5 ≤ remaining k) :
    (budget k:ℝ) * Fintype.card (Image k) / 2^N ≤ (1/2:ℝ)^k := by
  have hb : budget k * Fintype.card (Image k) * 2^k ≤ 2^N := by
    simp only [budget,Image,Fintype.card_fun,Fintype.card_fin,ZMod.card,
      show modulus (atRoot k) = 2^width (atRoot k) by unfold modulus; rfl,← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have hp : 0 < (k+1)^5 := by positivity
    unfold remaining at *
    omega
  rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast hb

noncomputable def independent (hk : atRoot k ≤ k) (G : Obs → Bool) :=
  𝔼 C, 𝔼 z, cell k hk G C z

theorem projected (hk : atRoot k ≤ k) (h : (k+1)^5 ≤ remaining k)
    {L : Type} [Fintype L] (label : Ks → L)
    (hl : Fintype.card L ≤ budget k) (J : L → Obs → Bool) :
    model k hk (fun s ↦ J (label s)) ≤
      (𝔼 s, independent k hk (J (label s))) + loss k := by
  let F := fun l (T : Fin N → Image k) ↦ cell k hk (J l) (Matrix.of T)
  have ht (l T z) : |F l T z| ≤ 1 := by
    obtain ⟨ha,hb⟩ := cell_range k hk (J l) (Matrix.of T) z
    exact (abs_of_nonneg ha).trans_le hb
  have hh := labeled label F ht
  have hb : (𝔼 s, |deviation s (F (label s))|) ≤ loss k := by
    apply Real.le_sqrt (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _) (by positivity) |>.mpr
    exact hh.trans (le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (Nat.cast_nonneg _)) (by positivity))
        (budget_le k h))
  rw [model_eq,Finset.expect_comm,← sub_le_iff_le_add',← Finset.expect_sub_distrib]
  refine le_trans (Finset.expect_le_expect ?_) hb
  intro s _
  refine le_trans (le_of_eq ?_) (le_abs_self _)
  simp only [deviation,F,independent,subset_eq]
  exact congrArg₂ (· - ·) (Fintype.expect_equiv Matrix.of.symm _ _ fun _ ↦ rfl)
    (Fintype.expect_equiv Matrix.of.symm _ _ fun _ ↦ rfl)

end FormalProof4FHE.LWE.GSWOneCircular.NativeHints
