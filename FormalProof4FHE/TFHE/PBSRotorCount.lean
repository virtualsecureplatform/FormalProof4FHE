module
public import FormalProof4FHE.TFHE.PBSRotorChecks
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Rotor
open Double Triple.Dormant Transcript
open scoped Classical
open ShuffleSum (preimage disp fibres)
open Letters (Alphabet)

variable {r : ℕ} (W : Fin r → C)

def mark (a : C) (i : Alphabet) : C × C :=
  match i.val with
  | 0 => (0,a)
  | 1 => (a,0)
  | 2 => (0,0)
  | _ => (-a,0)

def table (p : ℕ) := ∀ x y : C, (preimage (mark ∘ W) (x,y)).card = get p x y

theorem zero : table (r:=0) (fun _ => 1) 1 := by
  intro x y
  rw [first]
  by_cases h : ((0,0) : C × C) = (x,y)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    simp [preimage,disp,show (0 : C × C) = (0,0) from rfl]
  simp [preimage,disp,show (0 : C × C) ≠ (x,y) from h,h]

theorem next {p b : ℕ} (hp : table W p) (a : C) (hc : agrees p b a) :
    table (Fin.cons a W) b := by
  have he : mark ∘ (Fin.cons a W) = Fin.cons (mark a) (mark ∘ W) := by
    funext i
    cases i using Fin.cases <;> simp
  intro x y
  rw [he,ShuffleSum.counts,Fin.sum_univ_four,hc]
  rw [show mark a 0 = (0,a) from rfl, show mark a 1 = (a,0) from rfl,
    show mark a 2 = (0,0) from rfl, show mark a 3 = (-a,0) from rfl]
  simp only [Prod.mk_sub_mk,sub_zero,sub_neg_eq_add,hp _ _]
end Circuit.Rotor
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
