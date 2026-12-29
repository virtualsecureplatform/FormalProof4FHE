import FormalProof4FHE.LWE.GSWOneCircularStoredRankFinite

/-! # Security from a single approximate relation among the full subset responses -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredRank
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit hiding combine
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open StoredShuffle (joint diff matrix)

/-! ## A single approximate linear relation among the subset responses -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Tr" => HelperEntropy.Observation k
variable (χ : ProbComp (ZMod (modulus k)))
local notation "adv" => GSWOneCircular.advantage (native k) (dimension k) (publicSamples k) χ

theorem norm {n : ℕ} (c : Bits n → ℝ) :
    (𝔼 s, (∑ x, (Parity.walsh s x : ℝ)*c x)^2) = ∑ x, (c x)^2 := by
  have hp := SearchFiber.parseval c
  simp only [div_pow,← Finset.sum_div] at hp
  rw [Fintype.expect_eq_sum_div_card]
  have hc : (Fintype.card (Bits n):ℝ) ≠ 0 := by positivity
  field_simp at hp ⊢
  exact hp

noncomputable def residual (F : offer) (c : Ks → ℝ) (s : Ks) :=
  𝔼 A, ∑ x, matrix k χ F (joint k s A) x * c x

theorem row (F : offer) (c : Ks → ℝ) (s : Ks) :
    residual k χ F c s = diff k χ F * ∑ x, (Parity.walsh s x : ℝ)*c x := by
  simp only [residual,Finset.expect_sum_comm,← Finset.expect_mul,StoredShuffle.identity,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

theorem relation (F : offer) (c : Ks → ℝ) :
    (adv F)^2 * (∑ x, (c x)^2) = 𝔼 s, (residual k χ F c s)^2 := by
  simp only [StoredShuffle.advantage,sq_abs,row,mul_pow,← Finset.mul_expect,norm]

theorem energy (F : offer) (c : Ks → ℝ) :
    (adv F)^2 * (∑ x, (c x)^2) ≤
      𝔼 s, 𝔼 A, (∑ x, matrix k χ F (joint k s A) x * c x)^2 := by
  rw [relation]
  exact Finset.expect_le_expect fun _ _ ↦ square _

def Near (F : offer) (ε : ℝ) :=
  ∃ c : Ks → ℝ, 1 ≤ ∑ x, (c x)^2 ∧
    (𝔼 s, (residual k χ F c s)^2) ≤ ε

theorem near (F : offer) {ε : ℝ} (h : Near k χ F ε) : (adv F)^2 ≤ ε := by
  obtain ⟨c,hc,he⟩ := h
  rw [← relation] at he
  exact (le_mul_of_one_le_right (sq_nonneg _) hc).trans he

theorem pointwise (F : offer) {ε : ℝ} (c : Ks → ℝ) (hc : 1 ≤ ∑ x, (c x)^2)
    (h : ∀ Y : Tr × Tr, |∑ x, matrix k χ F Y x * c x| ≤ ε) :
    Near k χ F (ε^2) := by
  refine ⟨c,hc,?_⟩
  rw [← relation]
  refine (energy k χ F c).trans (Finset.expect_le Finset.univ_nonempty fun s _ ↦
    Finset.expect_le Finset.univ_nonempty fun A _ ↦ ?_)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h _) _

theorem pair (F : offer) {ε : ℝ} {p q : Ks} (hpq : p ≠ q)
    (h : ∀ Y : Tr × Tr, |matrix k χ F Y p - matrix k χ F Y q| ≤ ε) :
    Near k χ F (ε^2) := by
  let c : Ks → ℝ := fun x ↦ (if p = x then 1 else 0) - (if q = x then 1 else 0)
  refine pointwise k χ F c ?_ ?_
  · have he : (c p)^2 = 1 := by simp [c,hpq.symm]
    exact he.ge.trans (Finset.single_le_sum (f := fun x ↦ (c x)^2)
      (fun x _ ↦ sq_nonneg _) (Finset.mem_univ p))
  intro Y
  simp only [c,mul_sub,mul_ite,mul_one,mul_zero,Finset.sum_sub_distrib,Fintype.sum_ite_eq]
  exact h Y

end

/-! ## Security for fresh noise families and reusable interval correctness -/

section

variable (χ : DigitSlice.Noises) (F : Observers) {ε : ℕ → ℝ}

def Fits (k : ℕ) (l : ℕ) (e : ℝ) :=
  ∃ D, Missing k D l ∧ deviation k (χ k) (F k) D ≤ e

theorem secure (P : Polynomial ℕ) (he : negligible (fun i ↦ ENNReal.ofReal (ε i)))
    (h : ∀ᶠ i in atTop, Fits χ F i (P.eval i) (ε i)) : DigitSlice.Secure χ F := by
  apply SearchFiber.decay_of_square _ (fun _ ↦ abs_nonneg _)
  refine negligible_of_eventuallyLE ?_ (scaled P he)
  filter_upwards [h] with i hi
  obtain ⟨D,hd,hu⟩ := hi
  exact ENNReal.ofReal_le_ofReal ((approximation i (χ i) (F i) hd).trans
    (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)))

theorem direction (he : negligible (fun i ↦ ENNReal.ofReal (ε i)))
    (h : ∀ᶠ i in atTop, Near i (χ i) (F i) (ε i)) : DigitSlice.Secure χ F := by
  apply SearchFiber.decay_of_square _ (fun _ ↦ abs_nonneg _)
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [h] with i hi
  exact ENNReal.ofReal_le_ofReal (near i _ _ hi)

theorem exact_rank (h : ∀ᶠ i in atTop, (matrix i (χ i) (F i)).rank < 2^dimension i) :
    DigitSlice.Secure χ F := by
  refine negligible_of_eventuallyLE ?_ negligible_zero
  filter_upwards [h] with i hi
  rw [perfect i (χ i) (F i) hi,ENNReal.ofReal_zero]
  exact le_rfl

theorem family :
    Operational.Reusable noise ∧
      ∀ G : Observers, (∀ᶠ i in atTop, (matrix i (noise i) (G i)).rank < 2^dimension i) →
        DigitSlice.Secure noise G :=
  ⟨Operational.interval_correct,exact_rank noise⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.StoredRank
