import FormalProof4FHE.LWE.GSWOneCircularOnePassExpansion

/-! # Expanding shared Boolean circuits by gate count and distinct inputs -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.GateExpansion
open Finset
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open OnePass

section

variable {X : Type}
local notation "Sig" => X → Bool
local notation "Wires" => Finset (X → Bool)
local notation "SetS" => Signals X

/-! ## Substituting a single circuit output -/

def inputs (x : X) (a : Sig) := a x

/-- Transfer an arbitrary finite set of requested outputs W through
a circuit. Z records wires needed by the rest of a parallel circuit. -/
def Transfer (S T : SetS) (g : ℕ) : Prop :=
  ∀ (Z : SetS) (W : Wires), (↑W : SetS) ⊆ T ∪ Z →
    ∃ V : Wires, (↑V : SetS) ⊆ S ∪ Z ∧ V.card ≤ g+W.card ∧
      ∀ f, Once W f →
        Expansion inputs V (g+W.card-V.card) (fun x ↦ f (inputs x))

theorem unchanged {S Z : SetS} {W : Wires} (h : (↑W : SetS) ⊆ S ∪ Z) (g : ℕ) :
    ∃ V : Wires, (↑V : SetS) ⊆ S ∪ Z ∧ V.card ≤ g+W.card ∧
      ∀ f, Once W f →
        Expansion inputs V (g+W.card-V.card) (fun x ↦ f (inputs x)) :=
  ⟨W,h,Nat.le_add_left _ _,fun _ hf ↦ (Expansion.leaf hf).weaken (Nat.zero_le _)⟩

theorem single {S : SetS} {u : Sig} {A : Wires} {g : ℕ}
    (ha : (↑A : SetS) ⊆ S) (hg : A.card ≤ g+1)
    {t} (ht : Once A t) (he : ∀ x, t (inputs x) = u x) :
    Transfer S {u} g := by
  intro Z W hw
  by_cases hu : u ∈ W
  · let V := W.erase u ∪ A
    have hv : (↑V : SetS) ⊆ S ∪ Z := by
      intro x hx
      rcases mem_union.mp hx with h | h
      · obtain ⟨hn,hm⟩ := mem_erase.mp h
        exact Or.inr ((hw hm).resolve_left hn)
      exact Or.inl (ha h)
    have hb : V.card + (W.erase u ∩ A).card ≤ g + W.card := by
      unfold V
      rw [card_union_add_card_inter]
      have := card_erase_add_one hu
      omega
    refine ⟨V,hv,by omega,fun f hf ↦ ?_⟩
    have hp : (fun x ↦ plug f u t (inputs x)) = fun x ↦ f (inputs x) := by
      funext x
      rw [plug,he,show u x = inputs x u from rfl,Function.update_eq_self]
    rw [← hp]
    exact expand inputs hf ht hu (by omega)
  apply unchanged
  intro x hx
  exact Or.inr ((hw hx).resolve_left (fun he ↦ hu ((show x = u from he) ▸ hx)))

theorem constant (S : SetS) (b : Bool) : Transfer S {fun _ ↦ b} 0 :=
  single (A := ∅) (by simp) (by simp) (Once.const b) (fun _ ↦ rfl)

theorem gate {S : SetS} {a b : Sig} (ha : a ∈ S) (hb : b ∈ S) (p : Bool → Bool → Bool) :
    Transfer S {fun x ↦ p (a x) (b x)} 1 := by
  by_cases h : a = b
  · subst b
    exact single (A := {a} ∪ ∅) (by simpa) (by simp)
      ((Once.atom a).gate (Once.const false) (by simp) (fun x _ ↦ p x x)) (fun _ ↦ rfl)
  have hu : (↑({a} ∪ {b} : Wires) : SetS) ⊆ S := by simp [Set.insert_subset_iff,ha,hb]
  exact single hu (by simp [h]) ((Once.atom a).gate (Once.atom b) (by simp [h]) p)
    (fun _ ↦ rfl)

/-! ## The gate count telescopes through composition -/

theorem Transfer.series {S T Y : SetS} {m n : ℕ} (h : Transfer S T m) (k : Transfer T Y n) :
    Transfer S Y (m+n) := by
  intro Z W hw
  obtain ⟨U,hu,hc,hg⟩ := k Z W hw
  obtain ⟨V,hv,hd,hf⟩ := h Z U hu
  refine ⟨V,hv,by omega,fun f ha ↦ ?_⟩
  exact ((hg f ha).chain hf).weaken (by omega)

theorem Transfer.beside {S T : SetS} {m : ℕ} (h : Transfer S T m) (Y : SetS) :
    Transfer (S ∪ Y) (T ∪ Y) m := by
  intro Z W hw
  rw [Set.union_assoc] at hw ⊢
  exact h _ _ hw

theorem Transfer.parallel {S T Y : SetS} {m n : ℕ} (h : Transfer S T m)
    (k : Transfer S Y n) : Transfer S (T ∪ Y) (m+n) := by
  have hh := k.beside S
  rw [Set.union_self,Set.union_comm Y S] at hh
  rw [add_comm]
  exact hh.series (h.beside Y)

theorem Transfer.budget {S T : SetS} {m n : ℕ} (h : Transfer S T m) (hn : m ≤ n) :
    Transfer S T n := by
  intro Z W hw
  obtain ⟨V,hv,hc,hf⟩ := h Z W hw
  exact ⟨V,hv,by omega,fun f ha ↦ (hf f ha).weaken (by omega)⟩

theorem transfer {S T : SetS} {g : ℕ} (h : Builds S T g) : Transfer S T g := by
  induction h with
  | wires h => exact fun _ _ hu ↦ unchanged (hu.trans (Set.union_subset_union_left _ h)) _
  | constant S b => exact constant S b
  | gate ha hb p => exact gate ha hb p
  | series _ _ a b => exact a.series b
  | parallel _ _ a b => exact a.parallel b
  | budget _ hn ih => exact ih.budget hn

/-- For one output computed with g gates, keep s distinct input signals.
The pointwise expansion has at most g+1-s branching levels. -/
theorem circuit {S : SetS} {g : ℕ} {f : Sig} (h : Builds S {f} g) :
    ∃ V : Wires, (↑V : SetS) ⊆ S ∧ V.card ≤ g+1 ∧
      Expansion inputs V (g+1-V.card) f := by
  obtain ⟨V,hv,hc,hf⟩ := transfer h ∅ {f} (by simp)
  rw [Set.union_empty] at hv
  rw [card_singleton] at hc hf
  exact ⟨V,hv,hc,hf _ (Once.atom f)⟩

/-! ## A bound in terms of how many inputs the output needs -/

def Determines (V : Wires) (f : Sig) : Prop :=
  ∀ x y, (∀ i ∈ V, i x = i y) → f x = f y

/-- A semantic lower bound on the number of distinct input signals
that suffice to determine f. -/
def Needs (S : SetS) (f : Sig) (s : ℕ) : Prop :=
  ∀ V : Wires, (↑V : SetS) ⊆ S → Determines V f → s ≤ V.card

theorem needs_of_sensitive {S : SetS} {f : Sig} {s : ℕ}
    (i : Fin s → (Sig)) (hi : Function.Injective i)
    (h : ∀ j, ∃ x y, f x ≠ f y ∧ ∀ a ∈ S, a ≠ i j → a x = a y) :
    Needs S f s := by
  intro V hv hd
  have hm (j : Fin s) : i j ∈ V := by
    by_contra hn
    obtain ⟨x,y,hf,he⟩ := h j
    exact hf (hd x y fun a ha ↦ he a (hv ha) (fun e ↦ hn (e ▸ ha)))
  have ht : univ.image i ⊆ V := image_subset_iff.mpr fun j _ ↦ hm j
  simpa [card_image_of_injective _ hi] using card_le_card ht

theorem estimate {S : SetS} {g s b : ℕ} {f : Sig} (h : Builds S {f} g)
    (hs : Needs S f s) (hb : g+1 ≤ s+b)
    (cost : (Sig) → ℝ) {ε : ℝ} (hp : 0 ≤ ε)
    (leaf : ∀ (V : Wires), (↑V : SetS) ⊆ S → ∀ t, Once V t →
      cost (fun x ↦ t (inputs x)) ≤ ε)
    (step : ∀ a c d, (∀ x, (if d x then (1:ℝ) else 0) =
      (if a x then 1 else 0) + (if c x then 1 else 0)) → cost d ≤ cost a + cost c) :
    cost f ≤ 2^b*ε := by
  obtain ⟨V,hv,_,hf⟩ := circuit h
  have ht := hs V hv (fun _ _ he ↦ hf.agree he)
  exact (hf.weaken (by omega : g+1-V.card ≤ b)).estimate _ hp (leaf V hv) step

end

end FormalProof4FHE.LWE.GSWOneCircular.GateExpansion
