import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackSamplerResidual

/-! # Density of the support of Boolean functions of bounded binary degree -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Degree
open Prediction

variable {n : ℕ}

def flip (i : Fin n) (x : Bits n) : Bits n := fun j ↦ if j = i then !x j else x j

def toggle (i : Fin n) : Equiv.Perm (Bits n) :=
  have h : Function.Involutive (flip i) := by
    intro x
    funext j
    by_cases hj : j = i <;> simp [flip,hj]
  ⟨flip i,flip i,h,h⟩

def diff (f : Bits n → Bool) (i : Fin n) (x : Bits n) := f x ^^ f (flip i x)

/-- Binary degree via coordinate differences. A degree-zero function is constant. -/
def Low : ℕ → (Bits n → Bool) → Prop
  | 0, f => ∀ x y, f x = f y
  | d+1, f => ∀ i, Low d (diff f i)

theorem change (f : Bits n → Bool) (hne : ¬∀ x y, f x = f y) :
    ∃ i x, diff f i x = true := by
  by_contra! h
  have he (i : Fin n) (x : Bits n) : f (flip i x) = f x := by
    have hh := h i x
    unfold diff at hh
    cases hx : f x <;> cases hy : f (flip i x) <;> simp_all
  apply hne
  intro x y
  let patch := fun T : Finset (Fin n) ↦ fun j ↦ if j ∈ T then x j else y j
  suffices ∀ T, f (patch T) = f y by simpa [patch] using this Finset.univ
  intro T
  induction T using Finset.induction_on with
  | empty => simp [patch]
  | @insert i T hi ih =>
    by_cases hb : x i = y i
    · have hp : patch (insert i T) = patch T := by
        funext j
        by_cases hj : j = i <;> simp [patch,hj,hi,hb]
      rwa [hp]
    have hp : patch (insert i T) = flip i (patch T) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [patch,flip,hi]
        cases h₁ : x i <;> cases h₂ : y i <;> simp_all
      simp [patch,flip,hj]
    rwa [hp,he]

def bit (b : Bool) : ℝ := if b then 1 else 0

noncomputable def mass (f : Bits n → Bool) := 𝔼 x, bit (f x)

theorem double (f : Bits n → Bool) (i : Fin n) : mass (diff f i) ≤ 2 * mass f := by
  have he : (𝔼 x, bit (f (flip i x))) = mass f :=
    Fintype.expect_equiv (toggle i) _ _ (fun _ ↦ rfl)
  calc
    _ ≤ 𝔼 x, (bit (f x) + bit (f (flip i x))) := by
      apply Finset.expect_le_expect
      intro x _
      unfold diff
      cases f x <;> cases f (flip i x) <;> norm_num [bit]
    _ = _ := by rw [Finset.expect_add_distrib,he,two_mul]; rfl

theorem support (d : ℕ) (f : Bits n → Bool) (hd : Low d f) (x : Bits n) (hx : f x = true) :
    1 ≤ (2:ℝ)^d * mass f := by
  induction d generalizing f x with
  | zero =>
    have he (y) := (show f y = f x from hd y x).trans hx
    simp [mass,he,bit]
  | succ d ih =>
    by_cases hc : ∀ x y, f x = f y
    · have he (y) := (hc y x).trans hx
      simp only [mass,he,bit,ite_true,Finset.expect_const Finset.univ_nonempty,mul_one]
      exact one_le_pow₀ (by norm_num)
    obtain ⟨i,y,hy⟩ := change f hc
    apply (ih _ (hd i) y hy).trans
    rw [pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (double f i) (by positivity)

/-- A nonzero low-degree minorant of the acceptance indicator. -/
def Certificate (b : ℕ) (f : Bits n → Bool) : Prop :=
  ∃ (d : ℕ) (h : Bits n → Bool), 2^d ≤ b ∧ Low d h ∧
    (∃ x, h x = true) ∧ ∀ x, h x = true → f x = true

theorem lower (b : ℕ) (f : Bits n → Bool) (hc : Certificate b f) :
    1 ≤ (b:ℝ) * mass f := by
  obtain ⟨d,h,hb,hd,⟨x,hx⟩,hh⟩ := hc
  apply (support d h hd x hx).trans
  refine mul_le_mul (by exact_mod_cast hb) ?_ ?_ (Nat.cast_nonneg _)
  · apply Finset.expect_le_expect
    intro y _
    specialize hh y
    cases he : h y <;> cases hf : f y <;> simp_all [bit]
  apply Finset.expect_nonneg
  intro y _
  cases h y <;> norm_num [bit]

theorem constant (d : ℕ) (b : Bool) : Low d (fun _ : Bits n ↦ b) := by
  induction d generalizing b with
  | zero => exact fun _ _ ↦ rfl
  | succ d ih => exact fun _ ↦ ih (b ^^ b)

open BinaryTemplates (Agree)

theorem subcube (s : Bits n) (T : Finset (Fin n)) :
    Low T.card (fun x ↦ decide (Agree s T x)) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases ht : T = ∅
    · subst T
      simp only [Finset.card_empty,Low,Agree,Finset.notMem_empty,IsEmpty.forall_iff,
        implies_true,decide_true]
    have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ht)
    rw [← Nat.sub_add_cancel hp,Low]
    intro i
    by_cases hi : i ∈ T
    · have he : diff (fun x ↦ decide (Agree s T x)) i =
          (fun x ↦ decide (Agree s (T.erase i) x)) := by
        funext x
        have ha (y : Bits n) : Agree s T y ↔ y i = s i ∧ Agree s (T.erase i) y := by
          constructor
          · exact fun h ↦ ⟨h i hi, fun j hj ↦ h j (Finset.mem_erase.mp hj).2⟩
          rintro ⟨hy,h⟩ j hj
          by_cases e : j = i
          · exact e.symm ▸ hy
          exact h j (Finset.mem_erase.mpr ⟨e,hj⟩)
        have hb : Agree s (T.erase i) (flip i x) ↔ Agree s (T.erase i) x := by
          unfold Agree
          apply forall_congr'
          intro j
          apply forall_congr'
          intro hj
          simp [flip,(Finset.mem_erase.mp hj).1]
        simp only [diff,ha,hb]
        by_cases h : Agree s (T.erase i) x <;>
          cases hx : x i <;> cases s i <;> simp [flip,h,hx]
      rw [he,← Finset.card_erase_of_mem hi]
      exact ih _ (Finset.erase_ssubset hi)
    have he : diff (fun x ↦ decide (Agree s T x)) i = fun _ ↦ false := by
      funext x
      have ha : Agree s T (flip i x) ↔ Agree s T x := by
        unfold Agree
        apply forall_congr'
        intro j
        apply forall_congr'
        intro hj
        simp [flip,show j ≠ i from fun e ↦ hi (e ▸ hj)]
      simp [diff,ha]
    rw [he]
    exact constant _ _

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Degree
