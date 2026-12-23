module

public import FormalProof4FHE.TFHE.PBSPacking

@[expose] public section

/-!
# Transform-level bounds from rounded Stockham calls

The pack and unpack steps use one complex multiplication each. There
are five passes between them for a 512-point transform. A separate
induction bounds a dot product with one multiply-accumulate per row.
-/

open scoped ComplexConjugate

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier.Stockham

noncomputable section

variable {δ ε A : ℝ} {z : Packed} {a : Poly} {j : Index}

def transformError (δ : ℝ) := growth δ 5 * (1+δ) + δ

theorem transformError_nonneg (h : 0 ≤ δ) : 0 ≤ transformError δ :=
  add_nonneg (mul_nonneg (growth_nonneg h _) (by positivity)) h

/-- The initial, unscaled positive twist and the five positive-sign passes. -/
structure Encode (δ : ℝ) (a : Poly) (z : Packed) where
  twisted : Packed
  initial : ∀ i, ‖twisted i - twist a i‖ ≤ δ * ‖pack a i‖
  passes : Network δ 5 4 twisted z

theorem Encode.error (q : Encode δ a z) (hd : 0 ≤ δ) :
    power (z - dft 4 (twist a)) ≤ (transformError δ)^2 * (512 * power (twist a)) := by
  have hs : Stride 4 512 := by unfold Stride; decide
  have h₀ : power (q.twisted - twist a) ≤ δ^2 * power (twist a) := by
    rw [power, power, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simpa only [Pi.sub_apply, mul_pow, twist, norm_mul, norm_turn, mul_one] using
      pow_le_pow_left₀ (norm_nonneg _) (q.initial i) 2
  have hh : power q.twisted ≤ (1+δ)^2 * power (twist a) := by
    have h := power_add (x := twist a) zero_le_one hd (power_nonneg (twist a))
      (by rw [one_pow, one_mul]) h₀
    simpa only [add_sub_cancel] using h
  have hp := power_nonneg (twist a)
  have he : power (z - dft 4 q.twisted) ≤
      (growth δ 5 * (1+δ))^2 * (512 * power (twist a)) := by
    refine (q.passes.energy hs hd).trans ?_
    norm_num only [Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 512))
      (sq_nonneg (growth δ 5))).trans_eq (by ring)
  have hf : power (dft 4 (q.twisted - twist a)) ≤ δ^2 * (512 * power (twist a)) := by
    rw [hs.energy]
    norm_num only [Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_left h₀ (by norm_num : (0:ℝ) ≤ 512)).trans_eq (by ring)
  have h := power_add (mul_nonneg (growth_nonneg hd _) (by positivity)) hd
    (by positivity) he hf
  simpa only [dft_sub, sub_add_sub_cancel, transformError] using h

theorem Encode.forward (q : Encode δ a z) (hd : 0 ≤ δ) (he : transformError δ ≤ ε)
    (ha : ∀ i, |(a i:ℝ)| ≤ A) : Forward a (expand z) A ε := by
  have he' := (transformError_nonneg hd).trans he
  have ha' := (abs_nonneg _).trans (ha 0)
  have ht : power (twist a) ≤ 1024 * A^2 := by
    rw [twist_energy]
    calc
      _ ≤ ∑ _i : Index, A^2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (ha i) _
      _ = _ := by simp [Index]
  refine ⟨ha, mul_nonneg he' ha', ?_⟩
  change power (expand z - transform a) ≤ _
  rw [← transform_packed, ← expand_sub, expand_energy]
  refine (mul_le_mul_of_nonneg_left (q.error hd) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (pow_le_pow_left₀ (transformError_nonneg hd) he 2)
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 512))
    (mul_nonneg (by norm_num) (power_nonneg _)) (sq_nonneg _)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

/-- The negative-sign passes followed by the 1/512-scaled twist. -/
structure Decode (δ : ℝ) (z : Packed) (j : Index) (result : ℝ) where
  raw : Packed
  passes : Network δ 5 (-4) z raw
  final_twist : |result - unpack j (raw (index j) * turn (-(index j).val : ℤ)) / 512| ≤
    δ * ‖raw (index j)‖ / 512

theorem Decode.error {result : ℝ} (q : Decode δ z j result) (hd : 0 ≤ δ)
    (he : transformError δ ≤ ε) :
    |result - inverse (expand z) j| ≤ ε * mass (expand z) / 1024 := by
  have hs : Stride (-4) 512 := by unfold Stride; decide
  have ht := q.passes.pointwise hs hd (index j)
  have hh : ‖q.raw (index j)‖ ≤ (1 + growth δ 5) * total z := by
    refine (norm_le_norm_sub_add _ (dft (-4) z (index j))).trans ?_
    exact (add_le_add ht (dft_le _ _ _)).trans_eq (by ring)
  rw [inverse_packed, expand_mass]
  let f := fun x => unpack j (x * turn (-(index j).val : ℤ)) / 512
  have hf : |f (q.raw (index j)) - f (dft (-4) z (index j))| ≤ growth δ 5 * total z / 512 := by
    unfold f
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 512)]
    refine div_le_div_of_nonneg_right (le_trans (unpack_sub _ _ _) ?_) (by norm_num)
    rw [← sub_mul, norm_mul, norm_turn, mul_one]
    exact ht
  refine (abs_sub_le _ _ _).trans ((add_le_add q.final_twist hf).trans ?_)
  have h := mul_le_mul_of_nonneg_left hh hd
  have he' := mul_le_mul_of_nonneg_right he (total_nonneg z)
  unfold transformError at he'
  linarith only [h, he']

section Dot

variable {ι : Type*} [DecidableEq ι]

/-- A rounded complex sum, in any order that visits each row once.
The first multiplication is the step with zero accumulator. -/
inductive Accumulate (δ : ℝ) (x y : ι → ℂ) : Finset ι → ℂ → Prop
  | start : Accumulate δ x y ∅ 0
  | next {s : Finset ι} {v z : ℂ} (i : ι) (fresh : i ∉ s)
      (prior : Accumulate δ x y s v)
      (localError : ‖z - (v + x i*y i)‖ ≤ δ * (‖v‖ + ‖x i‖*‖y i‖)) :
      Accumulate δ x y (insert i s) z

def dotError (δ : ℝ) (n : ℕ) := (1+δ)^n - 1

theorem Accumulate.error {x y : ι → ℂ} {s : Finset ι} {v : ℂ}
    (h : Accumulate δ x y s v) (hd : 0 ≤ δ) :
    ‖v - ∑ i ∈ s, x i*y i‖ ≤ dotError δ s.card * ∑ i ∈ s, ‖x i‖ * ‖y i‖ := by
  induction h with
  | start => simp
  | @next s v z i fresh _ localError ih =>
    let a := ∑ j ∈ s, x j*y j
    let b := ∑ j ∈ s, ‖x j‖ * ‖y j‖
    have hv : ‖v‖ ≤ (1+δ)^s.card * b := by
      have ha : ‖a‖ ≤ b := by
        simpa only [norm_mul] using norm_sum_le s (fun j => x j*y j)
      refine (norm_le_norm_sub_add v a).trans ((add_le_add ih ha).trans_eq ?_)
      unfold dotError b
      ring
    rw [Finset.sum_insert fresh, Finset.sum_insert fresh, Finset.card_insert_of_notMem fresh,
      add_comm (x i*y i)]
    have he := norm_sub_le_norm_sub_add_norm_sub z (v+x i*y i) (a+x i*y i)
    rw [add_sub_add_right_eq_sub] at he
    refine he.trans ((add_le_add localError ih).trans ?_)
    have hp := mul_le_mul_of_nonneg_left hv hd
    have ha := pow_le_pow_right₀ (show 1 ≤ 1+δ by linarith) (show 1 ≤ s.card+1 by omega)
    rw [pow_one] at ha
    have ht := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ ‖x i‖ * ‖y i‖ by positivity)
    rw [pow_succ] at ht
    unfold b at hp
    unfold dotError
    rw [pow_succ]
    linarith only [hp,ht]

variable [Fintype ι]

theorem expanded_dot {x y : ι → Packed} {v : Packed}
    (h : ∀ i, Accumulate δ (fun a => x a i) (fun a => y a i) Finset.univ (v i))
    (hd : 0 ≤ δ) (he : dotError δ (Fintype.card ι) ≤ ε) (k : Index) :
    ‖expand v k - dotFD (expand ∘ x) (expand ∘ y) k‖ ≤ ε * products (expand ∘ x) (expand ∘ y) k := by
  have ht (i : Half) : ‖v i - ∑ a, x a i*y a i‖ ≤ ε * ∑ a, ‖x a i‖ * ‖y a i‖ := by
    have hi := (h i).error hd
    rw [Finset.card_univ] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right he (Finset.sum_nonneg fun _ _ => by positivity))
  obtain ⟨m,rfl⟩ := frequencies.surjective k
  cases m with
  | inl i =>
    change ‖expand _ (even i) - dotFD _ _ (even i)‖ ≤ ε * products _ _ (even i)
    simpa only [dotFD, products, Function.comp_apply, even_eq] using ht i
  | inr i =>
    change ‖expand _ (mirror i) - dotFD _ _ (mirror i)‖ ≤ ε * products _ _ (mirror i)
    simpa only [dotFD, products, Function.comp_apply, mirror_eq, ← map_mul, ← map_sum,
      ← map_sub, Complex.norm_conj] using ht i

end Dot

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier.Stockham
