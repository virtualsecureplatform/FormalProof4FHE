import FormalProof4FHE.LWE.GSWOneCircularFixedInputsGates

/-! # A common support and gate savings under arbitrary restrictions -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FixedInputs
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Switch.Slice.Partial.Graph.Gates (determines)
open Finset

section

variable {X Y : Type} {S T : Signals X} {m n : ℕ}

/-! ## Combining parallel gates without double counting -/

theorem parallel {V W U : Finset (X → Bool)} (R : Signals X)
    (h : Saves V (U.filter fun f ↦ f ∈ R) m)
    (g : Saves W (U.filter fun f ↦ f ∉ R) n) : Saves (V ∪ W) U (m+n) := by
  intro Y φ A ha
  obtain ⟨C,c,hc,hf,he⟩ := h φ A (fun f h ↦ ha f (mem_union_left _ h))
  obtain ⟨D,d,hd,hg,hu⟩ := g φ A (fun f h ↦ ha f (mem_union_right _ h))
  refine ⟨C ∪ D,c+d,hc.parallel hd,?_,?_⟩
  · intro f h
    by_cases ht : f ∈ R
    · exact (hf _ (mem_filter.mpr ⟨h,ht⟩)).mono Set.subset_union_left
    exact (hg _ (mem_filter.mpr ⟨h,ht⟩)).mono Set.subset_union_right
  have hp : (pinned φ (U.filter fun f ↦ f ∈ R)).card +
      (pinned φ (U.filter fun f ↦ f ∉ R)).card = (pinned φ U).card := by
    unfold pinned
    rw [← filter_comm (fun f ↦ Flat (f ∘ φ)) (fun f ↦ f ∈ R),
      ← filter_comm (fun f ↦ Flat (f ∘ φ)) (fun f ↦ f ∉ R)]
    exact card_filter_add_card_filter_not _
  have := pin_union φ V W
  omega

theorem budget {V U : Finset (X → Bool)} (h : Saves V U m) (hn : m ≤ n) :
    Saves V U n := by
  intro Y φ A ha
  obtain ⟨C,c,hc,hf,he⟩ := h φ A ha
  exact ⟨C,c,hc,hf,by omega⟩

/-! ## A support valid for all restrictions -/

/-- One support suffices before and after any restriction. The cost
of the restricted circuit plus its fixed input count is bounded by
the original cost plus the fixed output count. -/
theorem extract (h : Builds S T n) :
    ∀ U : Finset (X → Bool), (↑U : Signals X) ⊆ T →
      ∃ V : Finset (X → Bool), (↑V : Signals X) ⊆ S ∧ determines V U ∧ Saves V U n := by
  induction h with
  | wires h =>
    exact fun U hu ↦ ⟨U,hu.trans h,fun _ _ he ↦ he,same U⟩
  | constant S c =>
    intro U hu
    refine ⟨∅,by simp,?_,?_⟩
    · intro x y _ f hf
      rw [show f = fun _ ↦ c from hu hf]
    intro Y φ A _
    refine ⟨A,0,.wires Set.Subset.rfl,?_,by simp [pinned]⟩
    intro f hf
    rw [show f = fun _ ↦ c from hu hf]
    exact Or.inl ⟨c,fun _ ↦ rfl⟩
  | @gate S a b ha hb g =>
    intro U hu
    rcases U.eq_empty_or_nonempty with he|he
    · subst U
      exact ⟨∅,by simp,fun _ _ h ↦ h,budget (same _) (Nat.zero_le _)⟩
    have hh : U = {fun x ↦ g (a x) (b x)} := by
      obtain ⟨f,hf⟩ := he
      ext r
      exact ⟨fun h ↦ mem_singleton.mpr (hu h),fun h ↦
        (show f = r from (show f = _ from hu hf).trans (mem_singleton.mp h).symm) ▸ hf⟩
    subst U
    refine ⟨{a,b},by simp [Set.subset_def]; grind,?_,gate a b g⟩
    intro x y h f hf
    rw [mem_singleton.mp hf]
    exact congrArg₂ g (h a (by simp)) (h b (by simp))
  | @parallel S T W b c _ _ ih jh =>
    intro U hu
    obtain ⟨V,hv,dv,sv⟩ := ih (U.filter fun f ↦ f ∈ T) (fun _ h ↦ (mem_filter.mp h).2)
    obtain ⟨Z,hz,dz,sz⟩ := jh (U.filter fun f ↦ f ∉ T) (by
      intro f hf
      obtain ⟨hi,hn⟩ := mem_filter.mp hf
      exact (hu hi).resolve_left hn)
    refine ⟨V ∪ Z,by simpa using Set.union_subset hv hz,?_,parallel T sv sz⟩
    intro x y h f hf
    by_cases ht : f ∈ T
    · exact dv x y (fun v h' ↦ h v (mem_union_left _ h')) f (mem_filter.mpr ⟨hf,ht⟩)
    exact dz x y (fun v h' ↦ h v (mem_union_right _ h')) f (mem_filter.mpr ⟨hf,ht⟩)
  | series _ _ ih jh =>
    intro U hu
    obtain ⟨V,hv,dv,sv⟩ := jh U hu
    obtain ⟨Z,hz,dz,sz⟩ := ih V hv
    exact ⟨Z,hz,fun x y h ↦ dv x y (dz x y h),series sz sv⟩
  | budget _ h ih =>
    intro U hu
    obtain ⟨V,hv,dv,sv⟩ := ih U hu
    exact ⟨V,hv,dv,budget sv h⟩

theorem size {V U : Finset (X → Bool)} (h : Saves V U n) : V.card ≤ n + U.card := by
  let φ : Empty → X := Empty.elim
  have hf (f : X → Bool) : Flat (f ∘ φ) := ⟨false,fun x ↦ x.elim⟩
  obtain ⟨_,_,_,_,he⟩ := h φ ∅ (fun f _ ↦ Or.inl (hf f))
  have hp (C : Finset (X → Bool)) : pinned φ C = C :=
    filter_true_of_mem fun f _ ↦ hf f
  rw [hp,hp] at he
  omega

/-- The fixed inputs pay for any preparation of the remaining
wires and a possible final polarity change. -/
theorem compile {V : Finset (X → Bool)} {f : X → Bool}
    {p b : ℕ} {A : Signals Y} (h : Saves V {f} n) (hv : (↑V : Signals X) ⊆ S)
    (φ : Y → X) (ha : Builds A (pull φ S) p)
    (hs : p+n+2 ≤ b+(pinned φ V).card) : Builds A {f ∘ φ} b := by
  obtain ⟨C,c,hc,hf,he⟩ := h φ (pull φ S)
    (fun a hi ↦ Literal.wire (Set.mem_image_of_mem _ (hv hi)))
  have := one φ f
  exact (ha.series (hc.series (hf f (by simp)).finish)).budget (by omega)

/-- In the case of an entirely fixed view even the preparation can
be omitted. -/
theorem constant {A : Signals Y} {f : X → Bool} (φ : Y → X)
    (h : ∀ x y, φ x = φ y) : Builds A {f ∘ φ} n := by
  by_cases he : Nonempty Y
  · obtain ⟨y⟩ := he
    rw [show f ∘ φ = fun _ ↦ f (φ y) from funext fun x ↦ congrArg f (h _ _)]
    exact (Builds.constant A _).budget (Nat.zero_le _)
  · rw [show f ∘ φ = fun _ ↦ false from funext fun x ↦ False.elim (he ⟨x⟩)]
    exact (Builds.constant A _).budget (Nat.zero_le _)

end

end FormalProof4FHE.LWE.GSWOneCircular.FixedInputs
