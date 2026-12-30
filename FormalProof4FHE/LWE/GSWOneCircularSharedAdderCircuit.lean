import FormalProof4FHE.LWE.GSWOneCircularMaskCellArithmetic

/-! # A shared carry circuit for sums modulo a power of two -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SharedAdder
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

/-! ## Sharing carries in a fan-in-two circuit -/

section

variable {X : Type} {q w a b : ℕ} {S : Signals X}

/-- The shared XOR feeds both the sum and the next carry. -/
theorem full {p r t : X → Bool} (hp : p ∈ S) (hr : r ∈ S) (ht : t ∈ S) :
    Builds S ({fun x ↦ p x ^^ (r x ^^ t x)} ∪
      {fun x ↦ Bool.atLeastTwo (p x) (r x) (t x)}) 5 := by
  let U : Signals X := S ∪ {fun x ↦ r x ^^ t x}
  have hu : Builds S U 1 := .parallel (.wires Set.Subset.rfl) (.gate hr ht (· ^^ ·))
  have hp' : p ∈ U := Or.inl hp
  have hx : (fun x ↦ r x ^^ t x) ∈ U := Or.inr rfl
  have eq (u v w : Bool) : Bool.atLeastTwo u v w = ((v && w) || (u && (v ^^ w))) := by
    cases u <;> cases v <;> cases w <;> rfl
  simp only [eq]
  exact hu.series (.parallel (.gate hp' hx (· ^^ ·))
    (combine (.gate (Or.inl hr) (Or.inl ht) (· && ·)) (.gate hp' hx (· && ·)) (· || ·)))

def partialSum (f g : X → BitVec w) (n : ℕ) : Signals X :=
  {u | ∃ j < n, u = fun x ↦ (f x + g x).getLsbD j} ∪
    {fun x ↦ BitVec.carry n (f x) (g x) false}

/-- Keep all completed bits and a single carry. Arbitrary wiring in
the circuit model makes it possible to use the carry at the next gate. -/
theorem ripple (f g : X → BitVec w)
    (hf : ∀ i < w, (fun x ↦ (f x).getLsbD i) ∈ S)
    (hg : ∀ i < w, (fun x ↦ (g x).getLsbD i) ∈ S)
    (n : ℕ) (hn : n ≤ w) : Builds S (partialSum f g n) (5*n) := by
  induction n with
  | zero =>
    simp only [partialSum,BitVec.carry_zero,mul_zero]
    exact Builds.series (.constant S false) (.wires (by simp))
  | succ n ih =>
    let U := S ∪ partialSum f g n
    have hu : Builds S U (5*n) := by
      simpa only [zero_add] using (Builds.wires (Set.Subset.refl S)).parallel (ih (by omega))
    have hs := full (S := U) (Or.inl (hf n hn)) (Or.inl (hg n hn))
      (t := fun x ↦ BitVec.carry n (f x) (g x) false) (Or.inr (Or.inr rfl))
    have hw := (Builds.wires (Set.Subset.refl U)).parallel hs
    rw [Nat.mul_succ]
    refine hu.series (hw.series (.wires ?_))
    rintro u (⟨j,hj,rfl⟩ | rfl)
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hl|rfl
      · exact Or.inl (Or.inr (Or.inl ⟨j,hl,rfl⟩))
      · simp only [BitVec.getLsbD_add (show j < w from hn)]
        exact Or.inr (Or.inl rfl)
    · simp only [BitVec.carry_succ]
      exact Or.inr (Or.inr rfl)

end

/-! ## A linear gate bound per modular addition -/

section

variable {X : Type} {q w a b : ℕ} {S : Signals X}

theorem plus (hq : q = 2^w) {f g : X → ZMod q} (hf : Has S w f a) (hg : Has S w g b) :
    Has S w (fun x ↦ f x + g x) (a+b+5*w) := by
  let U := wires w f ∪ wires w g
  have h := ripple (S := U) (fun x ↦ word w (f x)) (fun x ↦ word w (g x))
    (fun i hi ↦ Or.inl ⟨⟨i,hi⟩,rfl⟩) (fun i hi ↦ Or.inr ⟨⟨i,hi⟩,rfl⟩) w le_rfl
  refine (hf.parallel hg).series (h.series (.wires ?_))
  rintro _ ⟨i,rfl⟩
  exact Or.inl ⟨i,i.isLt,by simp only [word_add hq]⟩

theorem sum (hq : q = 2^w) {I : Type} (f : I → X → ZMod q)
    (hf : ∀ i, Has S w (f i) a) (t : Finset I) :
    Has S w (fun x ↦ ∑ i ∈ t, f i x) (t.card * (a+5*w)) := by
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,Finset.card_empty,zero_mul]
    exact constant _
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi,Finset.card_insert_of_notMem hi]
    exact (plus hq (hf i) ih).budget (by rw [Nat.succ_mul t.card]; omega)

end

end FormalProof4FHE.LWE.GSWOneCircular.SharedAdder
