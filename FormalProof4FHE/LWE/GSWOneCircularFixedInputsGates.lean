import FormalProof4FHE.LWE.GSWOneCircularSwitchGates

/-! # Accounting for a constant in a Boolean gate -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FixedInputs
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Finset

section

variable {X Y : Type} {S T : Signals X} {m n : ℕ}

/-! ## Counting gates saved by fixing input wires -/

/-- A signal whose value is fixed throughout the restricted input. -/
def Flat (f : X → Bool) := ∃ c, ∀ x, f x = c

/-- A constant or an available signal with a unary Boolean map.
A subsequent two-input gate can absorb the map without extra gates. -/
def Literal (S : Signals X) (f : X → Bool) :=
  Flat f ∨ ∃ h ∈ S, ∃ p : Bool → Bool, ∀ x, f x = p (h x)

theorem Literal.wire {f : X → Bool} (hf : f ∈ S) : Literal S f :=
  Or.inr ⟨f,hf,id,fun _ ↦ rfl⟩

theorem Literal.map {f : X → Bool} (hf : Literal S f) (p : Bool → Bool) :
    Literal S (fun x ↦ p (f x)) := by
  rcases hf with ⟨c,hc⟩|⟨a,ha,r,hr⟩
  · exact Or.inl ⟨p c,fun x ↦ congrArg p (hc x)⟩
  · exact Or.inr ⟨a,ha,p ∘ r,fun x ↦ congrArg p (hr x)⟩

theorem Literal.mono {f : X → Bool} (hf : Literal S f) (h : S ⊆ T) : Literal T f := by
  rcases hf with hf|⟨a,ha,r,hr⟩
  · exact Or.inl hf
  exact Or.inr ⟨a,h ha,r,hr⟩

theorem Literal.finish {f : X → Bool} (hf : Literal S f) : Builds S {f} 1 := by
  rcases hf with ⟨c,hc⟩|⟨a,ha,r,hr⟩
  · rw [show f = fun _ ↦ c from funext hc]
    exact (Builds.constant S c).budget (Nat.zero_le _)
  rw [show f = fun x ↦ r (a x) from funext hr]
  exact .gate ha ha (fun b _ ↦ r b)

noncomputable def pinned (φ : Y → X) (V : Finset (X → Bool)) :=
  V.filter fun f ↦ Flat (f ∘ φ)

/-- A certificate also chooses input wires independently of the
restriction. They suffice to determine the original outputs. -/
def Saves (V U : Finset (X → Bool)) (n : ℕ) :=
  ∀ {Y : Type} (φ : Y → X) (A : Signals Y),
    (∀ f ∈ V, Literal A (f ∘ φ)) →
    ∃ (C : Signals Y) (b : ℕ), Builds A C b ∧
      (∀ f ∈ U, Literal C (f ∘ φ)) ∧
      b + (pinned φ V).card ≤ n + (pinned φ U).card

theorem same (V : Finset (X → Bool)) : Saves V V 0 := by
  intro Y φ A h
  exact ⟨A,0,.wires Set.Subset.rfl,h,le_rfl⟩

theorem series {V U R : Finset (X → Bool)} (h : Saves V U m) (g : Saves U R n) :
    Saves V R (m+n) := by
  intro Y φ A ha
  obtain ⟨C,c,hc,hf,he⟩ := h φ A ha
  obtain ⟨D,d,hd,hg,hu⟩ := g φ C hf
  exact ⟨D,c+d,hc.series hd,hg,by omega⟩

/-! ## Eliminating a gate with a fixed input -/

theorem pin_union (φ : Y → X) (U V : Finset (X → Bool)) :
    (pinned φ (U ∪ V)).card ≤ (pinned φ U).card + (pinned φ V).card := by
  rw [pinned,filter_union]
  exact card_union_le _ _

theorem one (φ : Y → X) (a : X → Bool) :
    (pinned φ {a}).card ≤ 1 := (card_filter_le _ _).trans (by simp)

theorem no (φ : Y → X) {a : X → Bool} (h : ¬ Flat (a ∘ φ)) :
    (pinned φ {a}).card = 0 := by simp [pinned,h]

theorem gate (a b : X → Bool) (g : Bool → Bool → Bool) :
    Saves {a,b} {fun x ↦ g (a x) (b x)} 1 := by
  intro Y φ A h
  let f (x : X) := g (a x) (b x)
  have ha := h a (by simp)
  have hb := h b (by simp)
  have hp : (pinned φ {a,b}).card ≤ (pinned φ {a}).card + (pinned φ {b}).card := by
    simpa only [singleton_union] using pin_union φ {a} {b}
  have zero (hf : Literal A (f ∘ φ))
      (hl : (pinned φ {a,b}).card ≤ 1 + (pinned φ {f}).card) :
      ∃ (C : Signals Y) (s : ℕ), Builds A C s ∧
        (∀ j ∈ ({f} : Finset (X → Bool)), Literal C (j ∘ φ)) ∧
        s + (pinned φ {a,b}).card ≤ 1 + (pinned φ {f}).card :=
    ⟨A,0,.wires Set.Subset.rfl,by simpa using! hf,by simpa only [zero_add] using hl⟩
  by_cases h₁ : Flat (a ∘ φ)
  · obtain ⟨c,hc⟩ := h₁
    have hm : Literal A (f ∘ φ) := by
      rw [show f ∘ φ = fun y ↦ g c ((b ∘ φ) y) by
        funext y
        exact congrArg (fun u ↦ g u ((b ∘ φ) y)) (hc y)]
      exact hb.map (g c)
    apply zero hm
    by_cases h₂ : Flat (b ∘ φ)
    · obtain ⟨d,hd⟩ := h₂
      have ht : Flat (f ∘ φ) :=
        ⟨g c d,fun y ↦ congrArg₂ g (hc y) (hd y)⟩
      have hc' : (pinned φ {f}).card = 1 := by
        rw [pinned,filter_true_of_mem (by simpa using ht),card_singleton]
      rw [hc']
      exact hp.trans (Nat.add_le_add (one φ a) (one φ b))
    · rw [no φ h₂,add_zero] at hp
      exact (hp.trans (one φ a)).trans (Nat.le_add_right _ _)
  rw [no φ h₁,zero_add] at hp
  by_cases h₂ : Flat (b ∘ φ)
  · obtain ⟨d,hd⟩ := h₂
    apply zero
    · rw [show f ∘ φ = fun y ↦ g ((a ∘ φ) y) d by
        funext y
        exact congrArg (g ((a ∘ φ) y)) (hd y)]
      exact ha.map (fun u ↦ g u d)
    exact (hp.trans (one φ b)).trans (Nat.le_add_right _ _)
  obtain ⟨p,hp',u,hu⟩ := ha.resolve_left h₁
  obtain ⟨t,ht,r,hr⟩ := hb.resolve_left h₂
  have he : f ∘ φ = fun y ↦ g (u (p y)) (r (t y)) := funext fun y ↦ congrArg₂ g (hu y) (hr y)
  have hc : Builds A {f ∘ φ} 1 := by
    rw [he]
    exact .gate hp' ht (fun x y ↦ g (u x) (r y))
  rw [no φ h₂] at hp
  refine ⟨_,1,hc,?_,by omega⟩
  simpa using! (Literal.wire (S := {f ∘ φ}) (f := f ∘ φ) rfl)

end

end FormalProof4FHE.LWE.GSWOneCircular.FixedInputs
