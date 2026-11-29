module
public import FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning
@[expose] public section

/-! The canonical PBS caller's trusted Hadamard shape, with raw coefficient
one at each ordered evaluation/key pair and native negative one at the
final output. Checked usize capacity totalizes the native construction. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardShape
open NativeGoldPackedShape (Shape Term)
open NativeUsizeMessage (Usize)

def pairTerm (count : Usize) (capacity : 2*count.val+1 < 2^64) (index : Fin count.val) : Term :=
  (1,⟨[⟨2*index.val,by have := index.isLt; omega⟩,
      ⟨2*index.val+1,by have := index.isLt; omega⟩],by change 2 < 2^64; decide⟩)

def outputTerm (count : Usize) (capacity : 2*count.val+1 < 2^64) : Term :=
  (NativeGoldArithmetic.neg 1,⟨[⟨2*count.val,by omega⟩],by change 1 < 2^64; decide⟩)

def build (vars width count : Usize) : Option Shape :=
  if capacity : 2*count.val+1 < 2^64 then
    some ⟨vars,width,⟨2*count.val+1,capacity⟩,
      ⟨List.ofFn (pairTerm count capacity) ++ [outputTerm count capacity],by
        simp only [List.length_append,List.length_ofFn,List.length_singleton]
        omega⟩⟩
  else none

theorem build_spec (vars width count : Usize) (shape : Shape) (computed : build vars width count = some shape) :
    ∃ capacity : 2*count.val+1 < 2^64,
      shape.numVariables = vars ∧ shape.width = width ∧ shape.numFactors.val = 2*count.val+1 ∧
      shape.terms.val = List.ofFn (pairTerm count capacity) ++ [outputTerm count capacity] := by
  unfold build at computed
  split at computed
  · rename_i capacity
    cases Option.some.inj computed
    exact ⟨capacity,rfl,rfl,rfl,rfl⟩
  · contradiction

theorem term_count (vars width count : Usize) (shape : Shape) (computed : build vars width count = some shape) :
    shape.terms.val.length = count.val+1 := by
  obtain ⟨_,_,_,_,terms⟩ := build_spec vars width count shape computed
  rw [terms,List.length_append,List.length_ofFn,List.length_singleton]

theorem pair_getter (vars width count : Usize) (shape : Shape) (computed : build vars width count = some shape) (index : Fin count.val) :
    ∃ capacity : 2*count.val+1 < 2^64, shape.terms.val[index.val]? = some (pairTerm count capacity index) := by
  obtain ⟨capacity,_,_,_,terms⟩ := build_spec vars width count shape computed
  refine ⟨capacity,?_⟩
  rw [terms,List.getElem?_append_left (by simpa only [List.length_ofFn] using index.isLt),List.getElem?_ofFn]
  simp only [dite_eq_left index.isLt]

theorem output_getter (vars width count : Usize) (shape : Shape) (computed : build vars width count = some shape) :
    ∃ capacity : 2*count.val+1 < 2^64, shape.terms.val[count.val]? = some (outputTerm count capacity) := by
  obtain ⟨capacity,_,_,_,terms⟩ := build_spec vars width count shape computed
  refine ⟨capacity,?_⟩
  rw [terms,List.getElem?_append_right (by simpa only [List.length_ofFn] using Nat.le_refl count.val),List.length_ofFn,Nat.sub_self]
  rfl

theorem indices_bound (vars width count : Usize) (shape : Shape) (computed : build vars width count = some shape) :
    ∀ term ∈ shape.terms.val, term.2.val ≠ [] ∧ ∀ index ∈ term.2.val, index.val < shape.numFactors.val := by
  obtain ⟨capacity,_,_,factors,terms⟩ := build_spec vars width count shape computed
  intro term member
  rw [terms] at member
  rcases List.mem_append.mp member with paired | output
  · obtain ⟨index,atIndex⟩ := List.mem_ofFn.mp paired
    subst term
    refine ⟨by simp only [pairTerm,ne_eq,List.cons_ne_nil,not_false_eq_true],?_⟩
    intro selected present
    rcases List.mem_cons.mp present with same | later
    · subst selected
      rw [factors]
      dsimp only
      have := index.isLt
      omega
    · have same := List.mem_singleton.mp later
      subst selected
      rw [factors]
      dsimp only
      have := index.isLt
      omega
  · have same := List.mem_singleton.mp output
    subst term
    refine ⟨by simp only [outputTerm,ne_eq,List.cons_ne_nil,not_false_eq_true],?_⟩
    intro selected present
    have same := List.mem_singleton.mp present
    subst selected
    rw [factors]
    dsimp only [outputTerm]
    omega

end FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardShape
