import FormalProof4FHE.LWE.GSWOneCircularBooleanRestrictionTree

/-! # Uniform partial assignments and conditioning on earlier terms -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BooleanRestriction
open Prediction

section

/-- A free coordinate is represented by none. Each fixed bit has L
indistinguishable copies, giving free probability 1/(2L+1). -/
abbrev Rho (n L : ℕ) := Fin n → Option (Bool × Fin L)

variable {n w t L : ℕ}
local notation "SetN" => Finset (Fin n)
local notation "State" => Rho n L
local notation "Event" => Rho n L → Prop

def run (ρ : State) (x : Bits n) : Bits n := fun i ↦
  match ρ i with
  | none => x i
  | some p => p.1

def fixed (ρ : State) (i : Fin n) (b : Bool) := ∃ l, ρ i = some (b,l)
def assigned (S : SetN) (b : Bits n) (ρ : State) := ∀ i ∈ S, fixed ρ i (b i)
def free (S : SetN) (ρ : State) := ∀ i ∈ S, ρ i = none
def extendsState (ρ τ : State) := ∀ i b, fixed ρ i b → fixed τ i b
def Up (H : Event) := ∀ ρ τ, extendsState ρ τ → H ρ → H τ

theorem fixed_run {ρ : State} {i : Fin n} {b : Bool} (h : fixed ρ i b) (x : Bits n) :
    run ρ x i = b := by
  obtain ⟨l,hl⟩ := h
  simp [run,hl]

theorem fixed_unique {ρ : State} {i : Fin n} {a b : Bool}
    (ha : fixed ρ i a) (hb : fixed ρ i b) : a = b := by
  obtain ⟨l,hl⟩ := ha
  obtain ⟨k,hk⟩ := hb
  exact (Prod.mk.inj (Option.some.inj (hl.symm.trans hk))).1

theorem assigned_up (S : SetN) (b : Bits n) : Up (assigned (L := L) S b) :=
  fun _ _ he h i hi ↦ he i _ (h i hi)

theorem up_and {P Q : Event} (h : Up P) (g : Up Q) : Up (fun ρ ↦ P ρ ∧ Q ρ) :=
  fun ρ τ e a ↦ ⟨h ρ τ e a.1,g ρ τ e a.2⟩

def clear (S : SetN) (ρ : State) : State := fun i ↦ if i ∈ S then none else ρ i

theorem clear_ext (S : SetN) (ρ : State) : extendsState (clear S ρ) ρ := by
  intro i b h
  by_cases hi : i ∈ S
  · simp [fixed,clear,hi] at h
  · simpa only [fixed,clear,ite_eq_right hi] using h

theorem up_clear {H : Event} (h : Up H) (S : SetN) : Up (fun ρ ↦ H (clear S ρ)) := by
  intro ρ τ e
  apply h
  intro i b hi
  have hρ := clear_ext S ρ i b hi
  have hn : i ∉ S := fun he ↦ by simp [fixed,clear,he] at hi
  simpa only [fixed,clear,ite_eq_right hn] using e _ _ hρ

def install (S : SetN) (b : Bits n) (ρ : State) (a : ↥S → Fin L) : State :=
  fun i ↦ if h : i ∈ S then some (b i,a ⟨i,h⟩) else ρ i

theorem clear_install (S : SetN) (b : Bits n) (ρ : State) (a : ↥S → Fin L)
    (h : free S ρ) : clear S (install S b ρ a) = ρ := by
  funext i
  by_cases hi : i ∈ S
  · simp [clear,hi,h i hi]
  · simp [clear,install,hi]

theorem install_assigned (S : SetN) (b : Bits n) (ρ : State) (a : ↥S → Fin L) :
    assigned S b (install S b ρ a) :=
  fun i hi ↦ ⟨a ⟨i,hi⟩,by simp [install,hi]⟩

theorem install_run (S : SetN) (b : Bits n) (ρ : State) (a : ↥S → Fin L)
    (h : free S ρ) : run (install S b ρ a) = run ρ ∘ plug S b := by
  funext x i
  by_cases hi : i ∈ S
  · simp [run,install,plug,hi,h i hi]
  · simp [run,install,plug,hi]

theorem free_to_fixed (S : SetN) (b : Bits n) (P Q : Event)
    (h : ∀ ρ, P ρ → free S ρ) (hq : ∀ ρ, P ρ → ∀ a, Q (install S b ρ a)) :
    mass P * (L:ℝ)^S.card ≤ mass Q := by
  have he : (Fintype.card (↥S → Fin L) : ℝ) = (L:ℝ)^S.card := by simp
  rw [← he]
  apply mass_injection (install S b) hq
  intro ρ τ hρ hτ a d e
  constructor
  · simpa only [clear_install _ _ _ _ (h ρ hρ),clear_install _ _ _ _ (h τ hτ)]
      using congrArg (clear S) e
  · funext i
    have hh := congrFun e i.val
    simpa [install,i.prop] using hh

def paint (S : SetN) (c : Bits n) (ρ : State) : State :=
  fun i ↦ if i ∈ S then (ρ i).map (fun p ↦ (c i,p.2)) else ρ i

theorem paint_assigned (S : SetN) (b c : Bits n) (ρ : State) (h : assigned S b ρ) :
    assigned S c (paint S c ρ) := by
  intro i hi
  obtain ⟨l,hl⟩ := h i hi
  exact ⟨l,by simp [paint,hi,hl]⟩

theorem paint_clear (S : SetN) (c : Bits n) (ρ : State) :
    clear S (paint S c ρ) = clear S ρ := by
  funext i
  by_cases hi : i ∈ S <;> simp [clear,paint,hi]

theorem paint_twice (S : SetN) (b c : Bits n) (ρ : State) (h : assigned S b ρ) :
    paint S b (paint S c ρ) = ρ := by
  funext i
  by_cases hi : i ∈ S
  · obtain ⟨l,hl⟩ := h i hi
    simp [paint,hi,hl]
  · simp [paint,hi]

theorem reassign (S : SetN) (b c : Bits n) (P Q : Event)
    (h : ∀ ρ, P ρ → assigned S b ρ) (hq : ∀ ρ, P ρ → Q (paint S c ρ)) :
    mass P ≤ mass Q := by
  have hi (ρ τ) (hρ : P ρ) (hτ : P τ) (_ _ : Unit) (e : paint S c ρ = paint S c τ) :
      ρ = τ ∧ () = () := by
    refine ⟨?_,rfl⟩
    simpa only [paint_twice _ _ _ _ (h ρ hρ),paint_twice _ _ _ _ (h τ hτ)]
      using congrArg (paint S b) e
  simpa using mass_injection (P := P) (Q := Q) (fun ρ (_ : Unit) ↦ paint S c ρ)
    (fun ρ hρ _ ↦ hq ρ hρ) hi

end

/-! ## Conditioning on the first conjunction that can still hold -/

section

variable {n w t L : ℕ}
local notation "Fn" => Bits n → Bool
local notation "SetN" => Finset (Fin n)
local notation "State" => Rho n L
local notation "Event" => Rho n L → Prop

def bad (t : ℕ) (f : Fn) (ρ : State) := ¬Short t (f ∘ run ρ)

def allowed (H : Event) (C : Term n) (S : SetN) (ρ : State) :=
  H ρ ∧ assigned (C.1 \ S) C.2 ρ ∧ free S ρ

def after (H : Event) (C : Term n) (S : SetN) (b : Bits n) (ρ : State) :=
  H (clear S ρ) ∧ assigned (C.1 \ S) C.2 ρ ∧ assigned S b ρ

def accepts (H : Event) (C : Term n) (ρ : State) := H ρ ∧ assigned C.1 C.2 ρ

theorem after_up {H : Event} (h : Up H) (C : Term n) (S : SetN) (b : Bits n) :
    Up (after H C S b) :=
  up_and (up_clear h _) (up_and (assigned_up _ _) (assigned_up _ _))

theorem after_mass {H : Event} (h : Up H) (C : Term n) (S : SetN) (b : Bits n) :
    mass (after H C S b) ≤ mass (accepts H C) := by
  apply reassign S b C.2 _ _ (fun _ hρ ↦ hρ.2.2)
  intro ρ hρ
  refine ⟨h _ _ (clear_ext S _) (by rw [paint_clear]; exact hρ.1),?_⟩
  intro i hi
  by_cases hs : i ∈ S
  · exact paint_assigned S b C.2 ρ hρ.2.2 i hs
  · simpa only [fixed,paint,ite_eq_right hs] using hρ.2.1 i (Finset.mem_sdiff.mpr ⟨hi,hs⟩)

theorem install_after {H : Event} {C : Term n} {S : SetN} {ρ : State}
    (h : allowed H C S ρ) (b : Bits n) (a : ↥S → Fin L) :
    after H C S b (install S b ρ a) := by
  refine ⟨by rw [clear_install _ _ _ _ h.2.2]; exact h.1,?_,install_assigned _ _ _ _⟩
  intro i hi
  have hs := (Finset.mem_sdiff.mp hi).2
  simpa [fixed,install,hs] using h.2.1 i hi

def child (H : Event) (C : Term n) (S : SetN) (t : ℕ) (f : Fn) (b : Bits n) (ρ : State) :=
  allowed H C S ρ ∧ ¬Short (t - S.card) ((f ∘ run ρ) ∘ plug S b)

def trial (H : Event) (C : Term n) (S : SetN) (t : ℕ) (f : Fn) (ρ : State) :=
  allowed H C S ρ ∧ bad t f ρ

def cost (L : ℕ) (t : ℕ) (f : Fn) :=
  ∀ H : Rho n L → Prop, Up H →
    mass (fun ρ ↦ H ρ ∧ bad t f ρ) ≤ (1/2:ℝ)^t * mass H

theorem child_bound {H : Event} (h : Up H) (C : Term n) (S : SetN)
    (f : Fn) (hc : cost L (t - S.card) f) (b : Bits n) :
    mass (child H C S t f b) * (L:ℝ)^S.card ≤
      (1/2:ℝ)^(t - S.card) * mass (accepts H C) := by
  refine le_trans ?_ ((hc _ (after_up h C S b)).trans
    (mul_le_mul_of_nonneg_left (after_mass h C S b) (by positivity)))
  apply free_to_fixed S b _ _ (fun _ hp ↦ hp.1.2.2)
  intro ρ hp a
  refine ⟨install_after hp.1 _ _,?_⟩
  unfold bad
  rw [install_run S b ρ a hp.1.2.2]
  exact hp.2

def expand (S : SetN) (b : ↥S → Bool) : Bits n :=
  fun i ↦ if h : i ∈ S then b ⟨i,h⟩ else false

theorem trial_bound {H : Event} (h : Up H) (C : Term n) (S : SetN)
    (f : Fn) (hc : cost L (t - S.card) f) :
    mass (trial H C S t f) * (L:ℝ)^S.card ≤
      (2:ℝ)^S.card * ((1/2:ℝ)^(t - S.card) * mass (accepts H C)) := by
  have he (ρ) (hρ : trial H C S t f ρ) :
      ∃ b ∈ (Finset.univ : Finset (↥S → Bool)), child H C S t f (expand S b) ρ := by
    by_contra! hh
    apply hρ.2
    apply read_set S
    intro b
    let d := fun i : ↥S ↦ b i
    have he : plug S (expand S d) = plug S b := by
      funext x i
      by_cases hi : i ∈ S <;> simp [plug,expand,hi,d]
    by_contra hb
    exact hh d (Finset.mem_univ _) ⟨hρ.1,by rw [he]; exact hb⟩
  refine (mul_le_mul_of_nonneg_right (mass_union Finset.univ
    (fun b ↦ child H C S t f (expand S b)) he) (by positivity)).trans ?_
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun b _ ↦ child_bound h C S f hc (expand S b))).trans ?_
  simp

end

end FormalProof4FHE.LWE.GSWOneCircular.BooleanRestriction
