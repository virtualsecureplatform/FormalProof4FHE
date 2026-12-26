module
public import FormalProof4FHE.TFHE.PBSFiberExtension
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slide
open Double Triple.Dormant Fiber

theorem pair (x y : Cipher) (cs : List Cipher) (h : History.independent (x::y::cs)) :
    History.independent (y::x::cs) := by
  rw [History.independent,History.independent] at h ⊢
  obtain ⟨hx,hy,hs⟩ := h
  refine ⟨?_,subfree hx (fun c hc => List.mem_cons_of_mem _ hc),hs⟩
  obtain ⟨d,hd,hu⟩ := hx
  obtain ⟨e,he,hv⟩ := hy
  change coeff x d = 1 at hu
  change coeff y e = 1 at hv
  change ∀ c ∈ y::cs, coeff c d = 0 at hd
  refine ⟨History.adjust e d (-coeff x e),?_,?_⟩
  · intro c hc
    rcases List.mem_cons.mp hc with rfl|hc
    · rw [linear,hu,mul_one,add_neg_cancel]
    rw [linear,hd c (List.mem_cons_of_mem _ hc),he c hc,mul_zero,add_zero]
  change coeff y _ = 1
  rw [linear,hd y List.mem_cons_self,mul_zero,add_zero,hv]

theorem permute {xs ys : List Cipher} (h : xs.Perm ys) (hi : History.independent xs) :
    History.independent ys := by
  induction h with
  | nil => exact trivial
  | cons c he ih =>
    rw [History.independent] at hi ⊢
    exact ⟨subfree hi.1 fun x hx => he.mem_iff.mpr hx, ih hi.2⟩
  | swap x y l => exact pair y x l hi
  | trans _ _ ih ik => exact ik (ih hi)

def ready : List Op → ℕ → Prop
  | [],_ => False
  | _::_,0 => True
  | o::os,i+1 => o.1 ≠ i ∧ o.2 ≠ i ∧ ready os i

instance readyDec (os : List Op) (i : ℕ) : Decidable (ready os i) := by
  induction os generalizing i with
  | nil => exact isFalse id
  | cons o os ih =>
    cases i with
    | zero => exact isTrue trivial
    | succ i =>
      rw [ready]
      exact instDecidableAnd

def skip (i j : ℕ) := if j < i then j else j-1

def liftIndex (i j : ℕ) := if j = i then 0 else skip i j + 1

theorem lift_other (i j : ℕ) (hj : j ≠ i) :
    liftIndex i j = skip i j + 1 := by simp [liftIndex,hj]

theorem lift_succ (i j : ℕ) :
    liftIndex (i+1) (j+1) = if j = i then 0 else liftIndex i j + 1 := by
  simp only [liftIndex,skip]
  split_ifs <;> omega

def bump (o : Op) : Op := (o.1+1,o.2+1)

def relocate (i : ℕ) (o : Op) : Op := (liftIndex i o.1,liftIndex i o.2)

end Circuit.Slide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
