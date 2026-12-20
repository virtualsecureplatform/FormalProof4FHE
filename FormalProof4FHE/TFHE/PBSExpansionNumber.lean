module
public import FormalProof4FHE.TFHE.PBSExpansionOrder
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Expansion
open Double Triple.Dormant
open Term
variable {n : ℕ} (t u x y : Term n)

variable (l : List (Term n))

def primary : Term n → ℕ
  | wireIn i => i.val
  | nandNode _ _ => 0

def address : List (Term n) → Term n → ℕ
  | [],x => primary x
  | z::zs,x => if x = z then n+1+zs.length else address zs x

theorem bound : address l x < n+1+l.length := by
  induction l with
  | nil =>
    rw [address,List.length_nil,Nat.add_zero]
    cases x with
    | wireIn i => exact i.isLt
    | nandNode => exact Nat.zero_lt_succ _
  | cons z zs ih =>
    rw [address,List.length_cons]
    split <;> omega

theorem generated (hx : x ∈ l) : n+1 ≤ address l x := by
  induction l with
  | nil => contradiction
  | cons z zs ih =>
    rw [address]
    split
    · exact Nat.le_add_right _ _
    next h => exact ih ((List.mem_cons.mp hx).resolve_left h)

def known (l : List (Term n)) (x : Term n) := depth x = 0 ∨ x ∈ l

theorem shrink (hx : known (u::l) x) (hn : x ≠ u) : known l x :=
  hx.imp_right fun h => (List.mem_cons.mp h).resolve_left hn

theorem identity (hx : known l x) (hy : known l y) (h : address l x = address l y) : x = y := by
  induction l with
  | nil =>
    simp only [known,List.not_mem_nil,or_false] at hx hy
    cases x with
    | nandNode => contradiction
    | wireIn i =>
      cases y with
      | nandNode => contradiction
      | wireIn j => exact congrArg wireIn (Fin.ext h)
  | cons z zs ih =>
    rw [address,address] at h
    have hl := bound x zs
    have hr := bound y zs
    split at h
    next h₁ =>
      split at h
      next h₂ => exact h₁.trans h₂.symm
      omega
    next h₁ =>
      split at h
      · omega
      next h₂ => exact ih (shrink z x zs hx h₁) (shrink z y zs hy h₂) h

theorem precedence (hs : l.Pairwise fun p q => priority t q ≤ priority t p)
    (hx : x ∈ l) (hy : y ∈ l) (h : address l y ≤ address l x) :
    priority t y ≤ priority t x := by
  induction l with
  | nil => contradiction
  | cons z zs ih =>
    obtain ⟨hl,hs⟩ := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp hx with rfl|hx
    · rcases List.mem_cons.mp hy with rfl|hy
      · exact le_rfl
      exact hl y hy
    by_cases hz : x = z
    · subst z
      rcases List.mem_cons.mp hy with rfl|hy
      · exact le_rfl
      exact hl y hy
    rw [address,address,ite_eq_right hz] at h
    split at h
    · exact False.elim (Nat.not_lt.mpr h (bound x zs))
    next he => exact ih hs hx ((List.mem_cons.mp hy).resolve_left he) h

theorem unknown (h : x ∉ l) : address l x < n+1 := by
  induction l with
  | nil => exact bound x []
  | cons a l ih =>
    simp only [List.mem_cons,not_or] at h
    rw [address,ite_eq_right h.1]
    exact ih h.2

theorem early_number (hx : known (schedule t) x) (hy : known (schedule t) y)
    (he : early t x) (h : address (schedule t) y ≤ address (schedule t) x) :
    early t y := by
  rcases hy with hy|hy
  · exact .inl hy
  rcases hx with hx|hx
  · have hk := (generated y _ hy).trans h
    have ha := unknown x (schedule t)
      (fun h => (internal t x ((listed t x).mp h)).ne' hx)
    exact False.elim (Nat.not_lt.mpr hk ha)
  exact initial t x y ((listed t x).mp hx) he (precedence t x y _ (sorted t) hx hy h)
end Circuit.Expansion
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
