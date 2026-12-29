import FormalProof4FHE.LWE.GSWOneCircularStoredShuffleIdentity

/-! # Exact and approximate bounds from the rank of full subset responses -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredRank
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit hiding combine
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open StoredShuffle (joint diff matrix)

/-! ## Averaging over masks with a common space of row functions -/

section

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] [Nonempty I]

noncomputable def project (p : Y → I → X) (A : Matrix X Y ℝ) : Matrix Y Y ℝ :=
  Matrix.of fun s x ↦ 𝔼 i, A (p s i) x

omit [Nonempty I] [Fintype X] [Fintype Y] in
theorem entry (p : Y → I → X) (A : Matrix X Y ℝ) (s x : Y) :
    project p A s x = 𝔼 i, A (p s i) x := rfl

omit [Nonempty I] in
theorem rank (p : Y → I → X) (A : Matrix X Y ℝ) : (project p A).rank ≤ A.rank := by
  let B : Matrix Y X ℝ := Matrix.of fun s u ↦ 𝔼 i, if p s i = u then (1:ℝ) else 0
  have h : project p A = B * A := by
    ext s x
    simp only [entry,B,Matrix.mul_apply,Matrix.of_apply,Finset.expect_mul,← Finset.expect_sum_comm,
      ite_mul,zero_mul,one_mul,Fintype.sum_ite_eq]
  rw [h]
  exact Matrix.rank_mul_le_right _ _

omit [Fintype X] [Fintype Y] in
theorem square (f : I → ℝ) : (𝔼 i, f i)^2 ≤ 𝔼 i, (f i)^2 := by
  let a := 𝔼 i, f i
  have h : (𝔼 i, (2*a*f i - a^2)) ≤ 𝔼 i, (f i)^2 :=
    by
      refine Finset.expect_le_expect fun i _ ↦ ?_
      nlinarith only [sq_nonneg (f i-a)]
  rw [Finset.expect_sub_distrib,← Finset.mul_expect,Finset.expect_const Finset.univ_nonempty] at h
  change a^2 ≤ _
  refine le_trans (le_of_eq ?_) h
  change a^2 = 2*a*a-a^2
  ring

end

/-! ## The exact and approximate real rank bounds in the full game -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
variable (χ : ProbComp (ZMod (modulus k)))
local notation "adv" => GSWOneCircular.advantage (native k) (dimension k) (publicSamples k) χ
local notation "Mes" => Matrix (HelperEntropy.Observation k × HelperEntropy.Observation k)
  (Bits (dimension k)) ℝ
local notation "sz" => (Fintype.card (Bits (dimension k)) : ℝ)

noncomputable def deviation (F : offer) (D : Mes) :=
  𝔼 s, 𝔼 x, (𝔼 A, (D (joint k s A) x - matrix k χ F (joint k s A) x))^2

noncomputable def meanSquare (F : offer) (D : Mes) :=
  𝔼 s, 𝔼 x, 𝔼 A, (D (joint k s A) x - matrix k χ F (joint k s A) x)^2

theorem deviation_le (F : offer) (D : Mes) : deviation k χ F D ≤ meanSquare k χ F D := by
  unfold deviation meanSquare
  refine Finset.expect_le_expect fun s _ ↦ Finset.expect_le_expect fun x _ ↦ ?_
  exact square _

theorem finite (F : offer) (D : Mes) :
    (sz - D.rank)/sz*(adv F)^2 ≤ deviation k χ F D := by
  rw [StoredShuffle.advantage,sq_abs]
  simp only [deviation,Finset.expect_sub_distrib,StoredShuffle.identity]
  refine le_trans ?_ (OverlapRank.against (project (joint k) D) (diff k χ F))
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (sub_le_sub_left (Nat.cast_le.mpr (rank _ _)) _) (Nat.cast_nonneg _)) (sq_nonneg _)

theorem count : Fintype.card (Ks) = 2^N := by
  simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]

theorem scalar {n r : ℕ} {a : ℝ} (hr : r < n)
    (h : ((n:ℝ) - r)/n*a^2 ≤ 0) : a = 0 := by
  have hp : 0 < (n:ℝ) - r := sub_pos.mpr (Nat.cast_lt.mpr hr)
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  by_contra he
  exact h.not_gt (mul_pos (div_pos hp hn) (sq_pos_of_ne_zero he))

theorem own (F : offer) : deviation k χ F (matrix k χ F) = 0 := by
  simp only [deviation,sub_self,sq,zero_mul,Finset.expect_const Finset.univ_nonempty]

theorem perfect (F : offer) (h : (matrix k χ F).rank < 2^N) : adv F = 0 := by
  rw [← count] at h
  exact scalar h ((finite k χ F (matrix k χ F)).trans_eq (own k χ F))

def Missing (D : Mes) (l : ℕ) := 2^N ≤ l * (2^N - D.rank)

theorem approximation (F : offer) {D : Mes} {l : ℕ} (h : Missing k D l) :
    (adv F)^2 ≤ (l:ℝ)*deviation k χ F D := by
  have hr : 1 ≤ (l:ℝ)*((sz - D.rank)/sz) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul,← Nat.cast_sub D.rank_le_card_width,
      ← Nat.cast_mul,Nat.cast_le,count]
    exact h
  refine (le_mul_of_one_le_left (sq_nonneg _) hr).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (finite k χ F D) (Nat.cast_nonneg _)

end

end FormalProof4FHE.LWE.GSWOneCircular.StoredRank
