import FormalProof4FHE.LWE.GSWOneCircularStoredParityCarry

/-! # Recovery with one exact linear equation in place of a noisy public body -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Equation
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Column.Profile.Noise (prob prob_sum)
open Digits.Carry (Offset IndexAt block hint roll unroll)
open scoped Classical

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "j₀" => Swap.first k
local notation "W" => block k
local notation "p" => prob (fresh k)
local notation "avg" => Conditional.mean k

noncomputable def cap := (2:ℝ)^scale k / modulus k

noncomputable def sample (s : Secret k) (A : AType) (F : R → ℝ) :=
  ∑ e, p e * F ((binaryEmbed s ᵥ* A) j₀ + e)

theorem upper (hk : 1 ≤ k) (s : Secret k) (A : AType) (F : R → ℝ) (hn : ∀ b, 0 ≤ F b) :
    sample k s A F ≤ cap k * ∑ t : Offset k, F (unroll k t (hint k s A)) := by
  let d := fun t : Offset k ↦ unroll k t (hint k s A) - (binaryEmbed s ᵥ* A) j₀
  let g := fun t : Offset k ↦ cap k * F (unroll k t (hint k s A))
  have hc : 0 ≤ cap k := by unfold cap; positivity
  refine le_trans (b := ∑ e : R, ∑ t : Offset k, if e = d t then g t else 0)
    (Finset.sum_le_sum fun e _ ↦ ?_) ?_
  · have hg (t : Offset k) : 0 ≤ if e = d t then g t else 0 := by
      split
      · exact mul_nonneg hc (hn _)
      exact le_rfl
    by_cases he : e ∈ support (fresh k)
    · obtain ⟨t,ht⟩ := Carry.carry k hk s A e he
      have heq : e = d t := by
        unfold d unroll
        rw [← ht,add_sub_cancel_left]
      refine le_trans ?_ (Finset.single_le_sum (fun t _ ↦ hg t) (Finset.mem_univ t))
      rw [ite_eq_left heq,ht]
      exact mul_le_mul_of_nonneg_right (Sketch.Noisy.fresh_point k hk e) (hn _)
    rw [prob,probOutput_eq_zero_of_not_mem_support he,ENNReal.toReal_zero,zero_mul]
    exact Finset.sum_nonneg fun t _ ↦ hg t
  rw [Finset.sum_comm,Finset.mul_sum]
  simp [g]

theorem lower (hk : 1 ≤ k) (s : Secret k) (A : AType) (F : R → ℝ) (hn : ∀ b, 0 ≤ F b) :
    F (hint k s A) ≤ ∑ i : IndexAt k, sample k s A (F ∘ roll k i) := by
  unfold sample
  rw [Finset.sum_comm]
  conv_lhs => rw [← one_mul (F _),← prob_sum (fresh k) (UniformInterval.sample_total _ _ _),
    Finset.sum_mul]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  rw [← Finset.mul_sum]
  by_cases he : e ∈ support (fresh k)
  · obtain ⟨i,hi⟩ := Carry.recover k hk s A e he
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    simp only [Function.comp_apply]
    rw [← hi]
    exact Finset.single_le_sum (f := fun l ↦ F (roll k l ((binaryEmbed s ᵥ* A) j₀ + e)))
      (fun _ _ ↦ hn _) (Finset.mem_univ i)
  simp [prob,probOutput_eq_zero_of_not_mem_support he]

noncomputable def point (s : Secret k) (x : Batch k) (A : AType) (b : R) :=
  Swap.hit k s (f (Exterior.patch k (Exterior.side k s x) A b))

theorem nonneg (s : Secret k) (x : Batch k) (A : AType) (b : R) :
    0 ≤ point k f s x A b := by unfold point Swap.hit; split <;> norm_num

noncomputable def success :=
  𝔼 s, avg (fun x ↦ 𝔼 A, point k f s x A (hint k s A))

theorem genuine :
    wins k f = 𝔼 s, avg (fun x ↦ 𝔼 A, sample k s A (point k f s x A)) := by
  rw [← origin,Swap.actual_avg,Swap.avg,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  simp only [sample,point,Exterior.replace]
  rw [Exterior.redraw k (fun y ↦ Swap.hit k s (f (Conditional.draw k s y)))]
  simp only [Conditional.expand,Swap.point,Swap.pack,add_zero,Conditional.draw]

def forward (t : Offset k) : Guess k := f ∘ Carry.edit k (unroll k t)
def reverse (i : IndexAt k) : Guess k := f ∘ Carry.edit k (roll k i)

theorem distribute {I : Type} [Fintype I] (g : Batch k → I → ℝ) :
    avg (fun x ↦ ∑ i, g x i) = ∑ i, avg (fun x ↦ g x i) := by
  simp only [Conditional.mean,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem scale_mean (a : ℝ) (g : Batch k → ℝ) :
    avg (fun x ↦ a * g x) = a * avg g := by
  unfold Conditional.mean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem sum_forward :
    (𝔼 s, avg (fun x ↦ 𝔼 A, cap k *
      ∑ t : Offset k, point k f s x A (unroll k t (hint k s A)))) =
    cap k * ∑ t, success k (forward k f t) := by
  simp only [success,forward,point,Function.comp_apply,Carry.patch,← Finset.mul_expect,
    scale_mean,Finset.expect_sum_comm,distribute]

theorem sum_reverse :
    (𝔼 s, avg (fun x ↦ 𝔼 A, ∑ i : IndexAt k, sample k s A (point k f s x A ∘ roll k i))) =
    ∑ i, wins k (reverse k f i) := by
  simp only [genuine,reverse,Finset.expect_sum_comm,distribute]
  simp only [sample,point,Function.comp_apply,Carry.patch]

theorem forward_bound (hk : 1 ≤ k) :
    wins k f ≤ cap k * ∑ t, success k (forward k f t) := by
  rw [genuine,← sum_forward]
  exact Finset.expect_le_expect fun s _ ↦ Trace.mono k fun x ↦
    Finset.expect_le_expect fun A _ ↦ upper k hk s A _ (nonneg k f s x A)

theorem reverse_bound (hk : 1 ≤ k) :
    success k f ≤ ∑ i, wins k (reverse k f i) := by
  rw [← sum_reverse]
  exact Finset.expect_le_expect fun s _ ↦ Trace.mono k fun x ↦
    Finset.expect_le_expect fun A _ ↦ lower k hk s A _ (nonneg k f s x A)

theorem cap_size :
    cap k * (Fintype.card (Offset k) : ℝ) = 2 * (N + 2 : ℝ) := by
  have hw : 0 < (W:ℝ) := by exact_mod_cast Carry.pos k
  have hq : (modulus k : ℝ) = 2^k * (W:ℝ) := by exact_mod_cast (Carry.factor k).symm
  rw [cap,hq,scale,pow_succ,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  field_simp

theorem choose_forward : ∃ t, 1 ≤ k →
    wins k f ≤ 2 * (N + 2 : ℝ) * success k (forward k f t) := by
  let g := fun t ↦ success k (forward k f t)
  have hn : Nonempty (Offset k) :=
    ⟨⟨0,Nat.mul_pos (by omega) (Carry.pos k)⟩⟩
  obtain ⟨t,_,ht⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
  refine ⟨t,fun hk ↦ (forward_bound k f hk).trans ?_⟩
  rw [← cap_size,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold cap; positivity)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    (Finset.sum_le_sum ht : ∑ i, g i ≤ ∑ _ : Offset k, g t)

theorem choose_reverse : ∃ i, 1 ≤ k →
    success k f ≤ (N + 2 : ℝ) * wins k (reverse k f i) := by
  let g := fun i ↦ wins k (reverse k f i)
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
  refine ⟨i,fun hk ↦ (reverse_bound k f hk).trans ?_⟩
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin,
    Nat.cast_add,Nat.cast_ofNat] using (Finset.sum_le_sum hi : ∑ a, g a ≤ ∑ _ : IndexAt k, g i)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Equation
