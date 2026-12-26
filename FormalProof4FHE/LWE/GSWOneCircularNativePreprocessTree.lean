import FormalProof4FHE.LWE.GSWOneCircularNativeWordSystems

/-! # Tail bound for the depth of a randomly restricted decision tree -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativePreprocess
open Prediction BooleanRestriction Filter
open scoped FormalProof4FHE ENNReal

/-! ## One query under a sparse random restriction -/

section

variable {n t m L d a r u v b : ℕ}
local notation "Fn" => Bits n → Bool
local notation "State" => Rho n L
local notation "Event" => Rho n L → Prop

def branch (i : Fin n) (f g : Fn) : Fn := fun x ↦ if x i then f x else g x

def setBit (H : Event) (i : Fin n) (b : Bool) : Event :=
  fun ρ ↦ H ρ ∧ fixed ρ i b

theorem set_up {H : Event} (h : Up H) (i : Fin n) (b : Bool) :
    Up (setBit H i b) := up_and h (fun _ _ e hb ↦ e _ _ hb)

theorem set_sum (H : Event) (i : Fin n) :
    mass (setBit H i true) + mass (setBit H i false) ≤ mass H :=
  mass_disjoint (fun _ ha ↦ ha.1) (fun _ ha ↦ ha.1) (fun _ ha hb ↦ by
    have hh := fixed_unique ha.2 hb.2
    contradiction)

def fails (H : Event) (r : ℕ) (f : Fn) : Event := fun ρ ↦ H ρ ∧ bad (r+1) f ρ

def extra (H : Event) (i : Fin n) (r : ℕ) (f : Fn) (b : Bool) : Event :=
  fun ρ ↦ H ρ ∧ free {i} ρ ∧ ¬ Short (r+1) ((f ∘ run ρ) ∘ plug {i} (fun _ ↦ b))

theorem install_extra {H : Event} (h : Up H) (i : Fin n) (r : ℕ) (f : Fn) (b : Bool) :
    mass (extra H i r f b) * (L:ℝ) ≤ mass (fails (setBit H i b) r f) := by
  have hh (ρ : State) (hp : extra H i r f b ρ) (a : ↥({i} : Finset (Fin n)) → Fin L) :
      fails (setBit H i b) r f (install {i} (fun _ ↦ b) ρ a) := by
    refine ⟨⟨h _ _ ?_ hp.1,install_assigned _ _ _ _ i (Finset.mem_singleton_self _)⟩,?_⟩
    · have he := clear_ext {i} (install {i} (fun _ ↦ b) ρ a)
      rwa [clear_install {i} (fun _ ↦ b) ρ a hp.2.1] at he
    unfold bad
    rw [install_run _ _ _ _ hp.2.1]
    exact hp.2.2
  simpa only [Finset.card_singleton,pow_one] using
    free_to_fixed {i} (fun _ ↦ b) _ _ (fun _ hp ↦ hp.2.1) hh

theorem split {H : Event} (i : Fin n) (r : ℕ) (f g : Fn) (ρ : State)
    (h : fails H (r+1) (branch i f g) ρ) :
    (fails (setBit H i true) (r+1) f ρ ∨ fails (setBit H i false) (r+1) g ρ) ∨
      extra H i r f true ρ ∨ extra H i r g false ρ := by
  obtain ⟨hρ,hbad⟩ := h
  unfold bad at hbad
  cases he : ρ i with
  | some p =>
    rcases p with ⟨b,l⟩
    have hb : fixed ρ i b := ⟨l,he⟩
    left
    cases b
    · right
      refine ⟨⟨hρ,hb⟩,?_⟩
      simpa [branch,Function.comp_def,fixed_run hb,bad] using hbad
    left
    refine ⟨⟨hρ,hb⟩,?_⟩
    simpa [branch,Function.comp_def,fixed_run hb,bad] using hbad
  | none =>
    right
    have hf : free {i} ρ := by simpa [free] using he
    by_contra! hh
    apply hbad
    apply read_set {i}
    intro w
    have hv : plug {i} w = plug {i} (fun _ ↦ w i) := by
      funext x j
      by_cases hj : j = i <;> simp [plug,hj]
    rw [hv,Finset.card_singleton,show r+1+1-1=r+1 by omega]
    cases hw : w i
    · have ha : Short (r+1) ((g ∘ run ρ) ∘ plug {i} (fun _ ↦ false)) :=
        Classical.byContradiction fun h ↦ hh.2 ⟨hρ,hf,h⟩
      simpa [Function.comp_def,branch,run,he,plug] using ha
    have ha : Short (r+1) ((f ∘ run ρ) ∘ plug {i} (fun _ ↦ true)) :=
      Classical.byContradiction fun h ↦ hh.1 ⟨hρ,hf,h⟩
    simpa [Function.comp_def,branch,run,he,plug] using ha

end

/-! ## The probability of a long branch after a random restriction -/

section

variable {n t m L d a r u v b : ℕ}
local notation "Fn" => Bits n → Bool
local notation "State" => Rho n L
local notation "Event" => Rho n L → Prop

theorem price_step (hl : 0 < L) (t r : ℕ) :
    ((t:ℝ)/L)^(r+1) + ((t:ℝ)/L)^r / L ≤ ((↑(t+1:ℕ):ℝ)/L)^(r+1) := by
  rw [pow_succ,← mul_one_div (((t:ℝ)/L)^r) (L:ℝ),← mul_add,← add_div, Nat.cast_succ,pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (by linarith) (by positivity)) _) (by positivity)

theorem tail (hl : 0 < L) {f : Fn} (hf : Short t f) (r : ℕ) (H : Event) (h : Up H) :
    mass (fails H r f) ≤ ((t:ℝ)/L)^r * mass H := by
  induction hf generalizing r H with
  | leaf a b =>
    have he : fails H r (fun _ ↦ b) = fun _ ↦ False := by
      funext ρ
      have hs : Short (r+1) ((fun _ : Bits n ↦ b) ∘ run ρ) := .leaf _ _
      simp only [fails,bad,hs,not_true_eq_false,and_false]
    rw [he,show mass (fun _ : State ↦ False) = 0 by simp [mass]]
    exact mul_nonneg (by positivity) (mass_nonneg _)
  | @branch t i f g _ _ ih ig =>
    cases r with
    | zero =>
      rw [pow_zero,one_mul]
      exact mass_mono fun _ hp ↦ hp.1
    | succ r =>
      have hs (d : ℕ) :
          mass (fails (setBit H i true) d f) + mass (fails (setBit H i false) d g) ≤
            ((t:ℝ)/L)^d * mass H := by
        refine (add_le_add (ih _ _ (set_up h i true)) (ig _ _ (set_up h i false))).trans ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (set_sum H i) (by positivity)
      have ha : mass (extra H i r f true) + mass (extra H i r g false) ≤
          (((t:ℝ)/L)^r / L) * mass H := by
        apply le_of_mul_le_mul_right _ (show (0:ℝ) < L by positivity)
        rw [add_mul,mul_right_comm (_ / (L:ℝ)),div_mul_cancel₀ _ (by positivity)]
        exact (add_le_add (install_extra h i r f true) (install_extra h i r g false)).trans (hs r)
      refine (mass_split (NativePreprocess.split (H := H) i r f g)).trans ?_
      refine (add_le_add ((mass_split fun _ hx ↦ hx).trans (hs (r+1)))
        ((mass_split fun _ hx ↦ hx).trans ha)).trans ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (price_step hl _ _) (mass_nonneg _)

theorem short_mean (hl : 0 < L) {f : Fn} (hf : Short t f) (r : ℕ) :
    (𝔼 ρ : State, miss (r+1) (f ∘ run ρ)) ≤ ((t:ℝ)/L)^r := by
  have he := tail hl hf r (fun _ ↦ True) (fun _ _ _ _ ↦ trivial)
  have hv (ρ : State) :
      miss (r+1) (f ∘ run ρ) =
        if fails (fun _ ↦ True) r f ρ then (1:ℝ) else 0 := by
    simp [miss,fails,bad]
  simp_rw [hv]
  rw [Fintype.expect_eq_sum_div_card,div_le_iff₀ (by positivity)]
  simpa [mass] using he

end

end FormalProof4FHE.LWE.GSWOneCircular.NativePreprocess
