import FormalProof4FHE.LWE.GSWOneCircularBooleanRestrictionState

/-! # A switching lemma for arbitrary disjunctions of bounded width -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BooleanRestriction
open Prediction

section

variable {n w t L : ℕ}
local notation "Fn" => Bits n → Bool
local notation "SetN" => Finset (Fin n)
local notation "State" => Rho n L
local notation "Event" => Rho n L → Prop

theorem power_sub (t s : ℕ) : (1/2:ℝ)^(t-s) ≤ 2^s * (1/2)^t := by
  apply le_of_mul_le_mul_left _ (show 0 < (1/2:ℝ)^s by positivity)
  rw [← mul_assoc,← mul_pow,one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_pow,one_mul,
    ← pow_add]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

theorem subset_bound (hl : 0 < L) {H : Event} (h : Up H) (C : Term n) (S : SetN)
    (f : Fn) (hc : cost L (t - S.card) f) :
    mass (trial H C S t f) ≤ (4/(L:ℝ))^S.card * ((1/2:ℝ)^t * mass (accepts H C)) := by
  apply le_of_mul_le_mul_right _ (show 0 < (L:ℝ)^S.card by positivity)
  refine (trial_bound h C S f hc).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (power_sub t S.card) (mass_nonneg _)) (by positivity)).trans ?_
  rw [mul_right_comm (((4:ℝ)/L)^S.card),← mul_pow,
    div_mul_cancel₀ _ (show (L:ℝ) ≠ 0 by positivity),show (4:ℝ) = 2*2 by norm_num,mul_pow]
  exact le_of_eq (by ring)

def rejects (C : Term n) (ρ : State) :=
  ∃ i ∈ C.1, fixed ρ i (!C.2 i)

theorem rejects_up (C : Term n) : Up (rejects (L := L) C) := by
  rintro ρ τ e ⟨i,hi,h⟩
  exact ⟨i,hi,e i _ h⟩

theorem no_both {C : Term n} {ρ : State}
    (h : assigned C.1 C.2 ρ) : ¬ rejects C ρ := by
  rintro ⟨i,hi,hf⟩
  have he := fixed_unique (h i hi) hf
  cases hx : C.2 i <;> simp [hx] at he

theorem classify (C : Term n) (ρ : State) (h : ¬ rejects C ρ) :
    assigned C.1 C.2 ρ ∨ ∃ S ∈ C.1.powerset.erase ∅,
      assigned (C.1 \ S) C.2 ρ ∧ free S ρ := by
  let S := C.1.filter fun i ↦ ρ i = none
  have ha : assigned (C.1 \ S) C.2 ρ := by
    intro i hi
    obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
    cases he : ρ i with
    | none => exact False.elim (hn (Finset.mem_filter.mpr ⟨hi,he⟩))
    | some a =>
      have hb : a.1 = C.2 i := by
        by_contra hne
        have hj : a.1 = !C.2 i := by cases h₁ : a.1 <;> cases h₂ : C.2 i <;> simp_all
        exact h ⟨i,hi,a.2,by rw [he,← hj]⟩
      exact ⟨a.2,by rw [he,← hb]⟩
  by_cases hs : S = ∅
  · left
    simpa [hs] using ha
  · exact .inr ⟨S,Finset.mem_erase.mpr
      ⟨hs,Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩,
      ha,fun _ hi ↦ (Finset.mem_filter.mp hi).2⟩

theorem missing_term (C : Term n) (T : Finset (Term n)) (ρ : State)
    (h : rejects C ρ) :
    disjunction (insert C T) ∘ run ρ = disjunction T ∘ run ρ := by
  obtain ⟨i,hi,hf⟩ := h
  funext x
  have hn : ¬holds C (run ρ x) := by
    intro he
    have hq := (he i hi).symm.trans (fixed_run hf _)
    cases hx : C.2 i <;> simp [hx] at hq
  simp [disjunction,hn]

theorem accepted_term (C : Term n) (T : Finset (Term n)) (ρ : State)
    (h : assigned C.1 C.2 ρ) (ht : 0 < t) :
    Short t (disjunction (insert C T) ∘ run ρ) := by
  have he : disjunction (insert C T) ∘ run ρ = fun _ ↦ true := by
    funext x
    exact decide_eq_true ⟨C,Finset.mem_insert_self _ _,fun i hi ↦ fixed_run (h i hi) x⟩
  rw [he]
  cases t with
  | zero => omega
  | succ => exact .leaf _ _

def active (C : Term n) (T : Finset (Term n)) (t : ℕ) (H : Event) (ρ : State) :=
  H ρ ∧ ¬rejects C ρ ∧ bad t (disjunction (insert C T)) ρ

theorem active_bound {H : Event} (h : Up H) (ht : 0 < t) (hl : 0 < L)
    (C : Term n) (hw : 8 * C.1.card ≤ L) (T : Finset (Term n))
    (ih : ∀ d < t, cost L d (disjunction (insert C T))) :
    mass (active C T t H) ≤ (1/2:ℝ)^t * mass (accepts H C) := by
  let f := disjunction (insert C T)
  refine (mass_union (C.1.powerset.erase ∅) (fun S ↦ trial H C S t f) ?_).trans ?_
  · rintro ρ ⟨hρ,hn,hb⟩
    rcases classify C ρ hn with ha | ⟨S,hs,hc⟩
    · exact False.elim (hb (accepted_term C T ρ ha ht))
    · exact ⟨S,hs,⟨hρ,hc⟩,hb⟩
  · have he (S : SetN) (hs : S ∈ C.1.powerset.erase ∅) : t - S.card < t :=
      Nat.sub_lt ht (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
        (Finset.mem_erase.mp hs).1))
    refine (Finset.sum_le_sum (fun S hs ↦ subset_bound hl h C S f (ih _ (he S hs)))).trans ?_
    rw [← Finset.sum_mul]
    have hx : 4/(L:ℝ) * C.1.card ≤ 1/2 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      linarith [show (8:ℝ) * C.1.card ≤ L by exact_mod_cast hw]
    exact mul_le_of_le_one_left (mul_nonneg (by positivity) (mass_nonneg _))
      (nonempty_sum C.1 (by positivity) hx)

end

/-! ## A switching lemma for arbitrary finite disjunctions of bounded width -/

section

variable {n w t L : ℕ}
local notation "State" => Rho n L

theorem switching (hl : 0 < L) (hw : 8 * w ≤ L) (t : ℕ)
    (T : Finset (Term n)) (ht : HasWidth w T) : cost L t (disjunction T) := by
  induction t using Nat.strong_induction_on generalizing T with
  | ind t ih =>
    by_cases hp : t = 0
    · subst t
      intro H _
      rw [pow_zero,one_mul]
      exact mass_mono (fun _ h ↦ h.1)
    have ht0 := Nat.pos_of_ne_zero hp
    induction T using Finset.induction_on with
    | empty =>
      intro H _
      have he : Short t (fun _ : Bits n ↦ false) := by
        cases t with
        | zero => omega
        | succ => exact .leaf _ _
      have hh (ρ : State) : Short t (disjunction ∅ ∘ run ρ) := by
        simpa [Function.comp_def,disjunction] using he
      have hm : mass (fun ρ : State ↦ H ρ ∧ bad t (disjunction ∅) ρ) = 0 := by
        simp [mass,bad,hh]
      rw [hm]
      exact mul_nonneg (by positivity) (mass_nonneg _)
    | @insert C T _ rec =>
      intro H hup
      have hc : 8 * C.1.card ≤ L :=
        (Nat.mul_le_mul_left _ (ht C (Finset.mem_insert_self _ _))).trans hw
      have hr : HasWidth w T := fun D hd ↦ ht D (Finset.mem_insert_of_mem hd)
      let B := fun ρ ↦ H ρ ∧ rejects C ρ
      have hx := rec hr B (up_and hup (rejects_up _))
      have hy := active_bound hup ht0 hl C hc T (fun d hd ↦ ih d hd _ ht)
      refine le_trans ?_ ((add_le_add hx hy).trans ?_)
      · apply mass_split
        rintro ρ ⟨hρ,hb⟩
        by_cases h : rejects C ρ
        · left
          rw [bad,missing_term C T ρ h] at hb
          exact ⟨⟨hρ,h⟩,hb⟩
        · exact .inr ⟨hρ,h,hb⟩
      · rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (mass_disjoint (fun _ h ↦ h.1) (fun _ h ↦ h.1)
          (fun _ h k ↦ no_both k.2 h.2)) (by positivity)

theorem switch_mean (hl : 0 < L) (hw : 8 * w ≤ L) (t : ℕ)
    (T : Finset (Term n)) (ht : HasWidth w T) :
    (𝔼 ρ : State, if bad t (disjunction T) ρ then (1:ℝ) else 0) ≤ (1/2)^t := by
  have he := switching hl hw t T ht (fun _ ↦ True) (fun _ _ _ _ ↦ trivial)
  rw [Fintype.expect_eq_sum_div_card,div_le_iff₀ (by positivity)]
  simpa [mass] using he

end

end FormalProof4FHE.LWE.GSWOneCircular.BooleanRestriction
