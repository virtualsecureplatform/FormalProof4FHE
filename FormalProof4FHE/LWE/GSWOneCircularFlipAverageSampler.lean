import FormalProof4FHE.LWE.GSWOneCircularFlipAverageMean

/-! # An exact finite sampler for a single hidden vertex change -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FlipAverage
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open VertexHint (flip)

/-! ## An explicit common denominator for the vertex weights -/

section
variable {n : ℕ}
local notation "Key" => Bits n
local notation "I" => Fin n

def denom (n m : ℕ) := 2 * Fintype.card (Bits n) * m.factorial

theorem denom_pos (n m : ℕ) : 0 < denom n m := by
  unfold denom
  positivity

def Integral (m : ℕ) (W : Key → ℝ) :=
  ∀ x, ∃ a : ℕ, denom n m * W x = (a:ℝ)

theorem contribution (U : Finset I) (hu : U.Nonempty) (x : Key) :
    ∃ a : ℕ, (denom n U.card:ℝ) * (fee U * mass U x) = a := by
  let h := (Finset.univ.filter fun y ↦ clear U y = x).card
  have hm : mass U x = (h:ℝ) / Fintype.card (Bits n) := by
    rw [mass,Fintype.expect_eq_sum_div_card]
    simp [h]
  refine ⟨n * (U.card-1).factorial * h,?_⟩
  rw [hm,fee,denom]
  obtain ⟨m,he⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hu).ne'
  rw [he,Nat.succ_sub_one,Nat.factorial_succ]
  push_cast
  field_simp

theorem integral_step (U : Finset I) (hu : U.Nonempty) (V : U → Key → ℝ)
    (hv : ∀ i : U, Integral (U.erase i.val).card (V i)) :
    Integral U.card (fun x ↦ fee U * mass U x + 𝔼 i, V i x) := by
  intro x
  obtain ⟨a,ha⟩ := contribution U hu x
  choose b hb using fun i ↦ hv i x
  have hr : denom n U.card = U.card * denom n (U.card-1) := by
    obtain ⟨m,he⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hu).ne'
    rw [he,Nat.succ_sub_one,denom,denom,Nat.factorial_succ,Nat.succ_eq_add_one]
    ring
  refine ⟨a + ∑ i, b i,?_⟩
  rw [mul_add,ha,Nat.cast_add,Nat.cast_sum,hr,Nat.cast_mul,Fintype.expect_eq_sum_div_card,
    Fintype.card_coe]
  congr 1
  have hp : (U.card:ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hu).ne'
  rw [mul_comm (U.card:ℝ),mul_assoc,mul_div_cancel₀ _ hp,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [Finset.card_erase_of_mem i.property] using hb i

end

/-! ## Positive weights for an exact comparison using a random neighboring vertex -/

section
variable {n : ℕ}
local notation "Key" => Bits n
local notation "I" => Fin n

noncomputable def cost (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | m+1 => n / (2 * ((m:ℝ)+1)) + cost n m

theorem nonneg (n m : ℕ) : 0 ≤ cost n m := by
  induction m with
  | zero => simp [cost]
  | succ m ih => rw [cost]; positivity

theorem positive {n : ℕ} (hn : 0 < n) : 0 < cost n n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [cost]
  exact add_pos_of_pos_of_nonneg (by positivity) (nonneg _ _)

theorem polynomial (n m : ℕ) : cost n m ≤ (n:ℝ) * m := by
  induction m with
  | zero => simp [cost]
  | succ m ih =>
    rw [cost,Nat.cast_succ,mul_add (n:ℝ),mul_one,add_comm ((n:ℝ)*m)]
    exact add_le_add (div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m])) ih

theorem descend (U : Finset I) (hu : U.Nonempty) (i : U) :
    fee U + cost n (U.erase i.val).card = cost n U.card := by
  rw [Finset.card_erase_of_mem i.property,fee]
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hu).ne'
  rw [hm,Nat.succ_sub_one,cost,Nat.cast_succ]

theorem weights (U : Finset I) : ∃ W : Key → ℝ, Integral U.card W ∧ (∀ x, 0 ≤ W x) ∧
    (∑ x, W x) = cost n U.card ∧
    ∀ f : Key → ℝ, mean U f - (𝔼 x, f x) = ∑ x, W x * change f x := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hu : U.Nonempty
    · have : Nonempty U := hu.to_subtype
      choose V hw hv ht he using fun i : U ↦ ih (U.erase i.val) (Finset.erase_ssubset i.property)
      refine ⟨fun x ↦ fee U * mass U x + 𝔼 i, V i x, integral_step U hu V hw,?_,?_,?_⟩
      · intro x
        have hf : 0 ≤ fee U := by unfold fee; positivity
        have hm : 0 ≤ mass U x :=
          Finset.expect_nonneg fun _ _ ↦ by split <;> norm_num
        exact add_nonneg (mul_nonneg hf hm) (Finset.expect_nonneg fun i _ ↦ hv i _)
      · rw [Finset.sum_add_distrib,← Finset.mul_sum,total,mul_one,← Finset.expect_sum_comm]
        simp only [ht]
        conv_lhs => lhs; rw [← Finset.expect_const (ι := U) Finset.univ_nonempty (fee U)]
        rw [← Finset.expect_add_distrib]
        simp only [descend U hu, Finset.expect_const Finset.univ_nonempty]
      intro f
      rw [recurrence U f hu]
      simp only [he,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,integrate,
        Finset.expect_mul,← Finset.expect_sum_comm]
    rw [Finset.not_nonempty_iff_eq_empty.mp hu]
    refine ⟨fun _ ↦ 0,fun _ ↦ ⟨0,by simp⟩,by simp,by simp [cost],?_⟩
    intro f
    have he (x : Key) : clear ∅ x = x := by funext j; simp [clear]
    simp [mean,he]

end

/-! ## A finite sampler for the weighted random flip comparison -/

section
variable {n : ℕ}
local notation "Key" => Bits n

theorem distribution {W : Key → ℝ} (h : Integral n W) (ht : (∑ x, W x) = cost n n)
    (hn : 0 < n) :
    ∃ P : ProbComp (Key), ∀ F : Key → ℝ,
      cost n n * expectation P F = ∑ x, W x * F x := by
  choose a ha using h
  let A := Σ x : Bits n, Fin (a x)
  have he : (Fintype.card A:ℝ) = (denom n n:ℝ) * cost n n := by
    simp only [A,Fintype.card_sigma,Fintype.card_fin,Nat.cast_sum,← ha,← Finset.mul_sum,ht]
  have hd := denom_pos n n
  have hc := positive hn
  have : Nonempty A := Fintype.card_pos_iff.mp (by
    have hp : (0:ℝ) < Fintype.card A := by rw [he]; positivity
    exact_mod_cast hp)
  let _ : SampleableType A := SampleableType.ofFintype A
  refine ⟨Sigma.fst <$> ($ᵗ A),fun F ↦ ?_⟩
  rw [expectation_map,SquaredBias.expectation_uniform_eq_sum_div,he]
  have hm : (∑ y : A, F y.1) = (denom n n:ℝ) * ∑ x, W x * F x := by
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← ha,
      mul_assoc,Finset.mul_sum]
  rw [hm]
  field_simp

theorem exists_sampler (n : ℕ) :
    ∃ P : ProbComp (Bits n), ∀ f : Bits n → ℝ,
      f (fun _ ↦ false) - (𝔼 x, f x) = cost n n * expectation P (change f) := by
  by_cases hn : 0 < n
  · obtain ⟨W,hi,_,ht,he⟩ := weights (n := n) Finset.univ
    rw [Finset.card_univ,Fintype.card_fin] at hi ht
    obtain ⟨P,hp⟩ := distribution hi ht hn
    refine ⟨P,fun f ↦ ?_⟩
    rw [hp,← he]
    have hz (x : Bits n) : clear Finset.univ x = fun _ ↦ false := by funext j; simp [clear]
    simp only [mean,hz,Finset.expect_const Finset.univ_nonempty]
  have hn' : n = 0 := by omega
  subst n
  refine ⟨pure (fun _ ↦ false),fun f ↦ ?_⟩
  have he (x : Bits 0) : f x = f (fun _ ↦ false) :=
    congrArg f (funext fun i ↦ Fin.elim0 i)
  rw [show (𝔼 x, f x) = f (fun _ ↦ false) by
    exact (Finset.expect_congr rfl (fun x _ ↦ he x)).trans
      (Finset.expect_const Finset.univ_nonempty _)]
  simp [cost]

noncomputable def sampler (n : ℕ) := (exists_sampler n).choose

theorem identity (f : Key → ℝ) :
    f (fun _ ↦ false) - (𝔼 x, f x) =
      cost n n * expectation (sampler n) (change f) :=
  (exists_sampler n).choose_spec f

theorem harmonic (n m : ℕ) :
    cost n m = (n:ℝ) / 2 * ∑ j ∈ Finset.range m, 1 / ((j:ℝ)+1) := by
  induction m with
  | zero => simp [cost]
  | succ m ih =>
    rw [cost,ih,Finset.sum_range_succ,mul_add,add_comm]
    field_simp

theorem lower (hn : 0 < n) : (1:ℝ) ≤ 2 * cost n n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [cost,Nat.cast_succ]
  have he : ((m:ℝ)+1) / (2 * ((m:ℝ)+1)) = 1/2 := by field_simp
  rw [he]
  linarith [nonneg (m+1) m]

theorem upper (n : ℕ) : cost n n ≤ (n:ℝ)^2 := by
  rw [sq]
  exact polynomial n n

end

end FormalProof4FHE.LWE.GSWOneCircular.FlipAverage
