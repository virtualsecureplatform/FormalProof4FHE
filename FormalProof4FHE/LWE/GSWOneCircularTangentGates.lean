import FormalProof4FHE.LWE.GSWOneCircularTangentFormula

/-! # The deterministic triangular compiler, including fresh noise addition -/

open Matrix OracleComp
open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Formula
open Recycle Restriction GSWSampling GSWTranscriptCompiler GSWQuadraticPreimageGSW
  GSWGadget

variable {q d m n l : ℕ} [NeZero q] (a : ℕ)

def TermFits (b : ℕ) (T : Input q d m → Product.Term q n) :=
  (∀ i, Fits b (fun x ↦ (T x).1 i)) ∧ Fits b (fun x ↦ (T x).2)

omit [NeZero q] in
theorem zero (b : ℕ) : TermFits (q := q) (n := n) (d := d) (m := m) b (fun _ ↦ 0) :=
  ⟨fun _ ↦ Fits.constant _, Fits.constant _⟩

omit [NeZero q] in
theorem read (u v : Fin d) :
    TermFits 3 (fun x : Input q d m ↦ Triangle.read (translated a x) u v) := by
  by_cases h : u ≠ v
  · simp only [Triangle.read, dite_eq_left h]
    constructor
    · intro i
      simpa only [zero_sub] using (Fits.constant (b := 0) 0).sub
        (mask (m := m) (q := q) a i (Triangle.slot u v h))
    exact body a _
  simp only [Triangle.read, dite_eq_right h]
  exact zero _

variable (e : Fin d ⊕ Fin l ≃ Fin n)

omit [NeZero q] in
theorem raised (T : Input q d m → Product.Term q d) (h : TermFits 3 T) :
    TermFits 3 (fun x ↦ Core.raiseTerm e (T x)) := by
  refine ⟨fun i ↦ ?_,h.2⟩
  obtain ⟨u,rfl⟩ := e.surjective i
  cases u with
  | inl u => simpa only [Core.raiseTerm, join, Equiv.coe_fn_mk, Equiv.symm_apply_apply,
      Sum.elim_inl] using h.1 u
  | inr u =>
    simp only [Core.raiseTerm, join, Equiv.coe_fn_mk, Equiv.symm_apply_apply, Sum.elim_inr]
    exact Fits.constant _

omit [NeZero q] in
theorem builder (i j : Fin n) :
    TermFits 3 (fun x : Input q d m ↦ Core.builder e (translated a x) 0 i j) := by
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  cases i <;> cases j <;> simp only [Core.builder, Equiv.symm_apply_apply]
  · exact raised e _ (read a _ _)
  all_goals exact zero _

omit [NeZero q] in
theorem amplify (t : ℕ) (T : Input q d m → Product.Term q n) (h : TermFits 3 T) :
    TermFits 4 (fun x ↦ Product.amplify a t (T x)) := by
  by_cases ht : t < a
  · simp only [Product.amplify, ht, ite_true]
    exact zero _
  simp only [Product.amplify, ht, ite_false]
  exact ⟨fun i ↦ Fits.scale _ (h.1 i), Fits.scale _ h.2⟩

variable (g : Parameters q) (p : ℕ)
local notation "M" => errorCount g n p
local notation "N" => Nat.choose d 2

theorem correction (c : Fin M) :
    TermFits 4 (fun x : Input q d m ↦ Core.term e (translated a x) a g p c) := by
  refine Fin.addCases (fun _ ↦ ?_) (fun k ↦ ?_) c
  · simp only [Core.term, Product.term, Fin.addCases_left]
    exact zero _
  simp only [Core.term, Product.term, Fin.addCases_right, Product.control]
  cases h : (fullLayout g n).coordinate k with
  | none => exact zero _
  | some j =>
    by_cases hj : j = encryptedIndex g k
    · simp only [hj, ite_true]
      exact zero _
    simp only [hj, ite_false]
    exact amplify a _ _ (builder a e _ _)

def processed (x : Input q d M) : BatchTranscript (ZMod q) d M :=
  let X := translated a x
  let Y := (simulate (Core.compiler e a g p) (X,recycle X x.coins)).2
  (Y.1,Y.2 + x.error)

theorem processed_mask (i : Fin d) (j : Fin M) :
    Fits (N*5+5) (fun x ↦ (processed a e g p x).1 i j) :=
  (recycle_mask a i j).sub ((correction a e g p j).1 (e (.inl i)))

theorem processed_body (j : Fin M) :
    Fits (N*5+6) (fun x ↦ (processed a e g p x).2 j) :=
  ((recycle_body a j).add (correction a e g p j).2).add
    (show Fits 0 (fun x : Input q d M ↦ x.error j) from ⟨.noise j,le_rfl,fun _ ↦ rfl⟩)

def output (x : Input q d M) : BatchTranscript (ZMod q) n M :=
  extend e g p (fun _ ↦ false) 0 (processed a e g p x)

theorem output_mask (i : Fin n) (j : Fin M) :
    Fits (N*5+6) (fun x ↦ (output a e g p x).1 i j) := by
  have hm : Fits (N*5+5) (fun x ↦ (masks e ((processed a e g p x).1,0)) i j) := by
    obtain ⟨u,rfl⟩ := e.surjective i
    change Fits _ (fun x ↦ join e (Fin M → ZMod q) ((processed a e g p x).1,0) (e u) j)
    cases u <;> simp only [join, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
    · exact processed_mask a e g p _ _
    exact Fits.constant _
  exact hm.sub (Fits.constant (b := 0) _)

theorem output_body (j : Fin M) :
    Fits (N*5+8) (fun x ↦ (output a e g p x).2 j) :=
  ((processed_body a e g p j).add (Fits.constant (b := 0) _)).sub (Fits.constant (b := 0) _)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Formula
