module
public import FormalProof4FHE.TFHE.PBSSlideExample
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Cone
open Double Triple.Dormant

/-- A cache lookup on the relative register indices of the previous
instructions. It recognizes duplicates in either order. -/
def find : List Op → Op → Option ℕ
  | [],_ => none
  | _::_,(0,_) => none
  | _::_,(_+1,0) => none
  | p::ps,(a+1,b+1) =>
    if p = (a,b) ∨ p = (b,a) then some 0 else (find ps (a,b)).map Nat.succ

section
variable {α : Type} (N : α → α → α) (f : ℕ → α)
def eval : List Op → ℕ → α
  | [] => f
  | o::os => Shared.Circuit.push (N (eval os o.1) (eval os o.2)) (eval os)

theorem selected (comm : ∀ x y, N x y = N y x) (os : List Op) (o : Op)
    (i : ℕ) (h : find os o = some i) :
    eval N f os i = N (eval N f os o.1) (eval N f os o.2) := by
  induction os generalizing i o with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨a,b⟩ := o
    cases a with
    | zero => contradiction
    | succ a =>
      cases b with
      | zero => contradiction
      | succ b =>
        rw [find] at h
        split at h
        next he =>
          cases h
          rcases he with rfl|rfl
          · rfl
          exact comm _ _
        next =>
          obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp h
          exact ih (a,b) j hj
end

structure Slice where
  code : List Op
  index : ℕ → ℕ

def rename (r : Slice) (p : Op) : Op := (r.index p.1,r.index p.2)

def demand (p : Op) (js : List ℕ) : List ℕ :=
  if 0 ∈ js then p.1 :: p.2 :: (js.filter (fun j => j != 0)).map Nat.pred else (js.filter (fun j => j != 0)).map Nat.pred

def includeGate (r : Slice) (p : Op) : Slice :=
  match find r.code (rename r p) with
  | some i => ⟨r.code,Shared.Circuit.push i r.index⟩
  | none => ⟨rename r p :: r.code,Shared.Circuit.push 0 (fun j => r.index j + 1)⟩

def slice (n : ℕ) : List Op → List ℕ → Slice
  | [],_ => ⟨[],fun i => i % (n+1)⟩
  | p::ps,js =>
    let r := slice n ps (demand p js)
    if 0 ∈ js then includeGate r p else ⟨r.code,Shared.Circuit.push 0 r.index⟩

end Circuit.Cone
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
