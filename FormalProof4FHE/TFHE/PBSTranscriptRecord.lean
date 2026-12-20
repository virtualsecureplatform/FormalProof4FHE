module
public import FormalProof4FHE.TFHE.PBSTranscriptPlan
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Transcript
open Double Triple.Dormant
variable {n : ℕ} {X Y D C : Type} [Inhabited Y]
variable (R : Log n Y → Fin n → D) (observe : D → X → Y)

def fresh (x : Fin n → X) : Log n Y :=
  play (fun y i => observe (R y i) (x i))

theorem fresh_iff (h : Prior R) (x : Fin n → X) (y : Log n Y) :
    fresh R observe x = y ↔ ∀ i, observe (R y i) (x i) = y i :=
  unique _ (respond R h fun i d => observe d (x i)) y

variable (tag : D → X → C)

def record (x : Fin n → X) (i : Fin n) : C :=
  tag (R (fresh R observe x) i) (x i)

theorem restore (h : Prior R)
    (ht : ∀ d x y, tag d x = tag d y → observe d x = observe d y)
    {x z : Fin n → X} (he : record R observe tag x = record R observe tag z) :
    fresh R observe x = fresh R observe z := by
  let a := fresh R observe x
  let b := fresh R observe z
  have ha := (fresh_iff R observe h x a).mp rfl
  have hb := (fresh_iff R observe h z b).mp rfl
  suffices hp : ∀ k : ℕ, ∀ i : Fin n, i.val < k → a i = b i from
    funext fun i => hp n i i.isLt
  intro k
  induction k with
  | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    intro i hi
    have hi' : R a i = R b i :=
      h _ _ i fun j hj => ih j (lt_of_lt_of_le hj (Nat.le_of_lt_succ hi))
    have ht' : tag (R a i) (x i) = tag (R b i) (z i) := congrFun he i
    rw [hi'] at ht'
    rw [←ha i,←hb i,hi']
    exact ht _ _ _ ht'

theorem histories [Fintype X] [Nonempty X] [Fintype C] [DecidableEq Y]
    (h : Prior R) (ht : ∀ d x y, tag d x = tag d y → observe d x = observe d y) :
    (Finset.univ.image (fresh R observe)).card ≤ Fintype.card C ^ n := by
  refine (SliceCell.image_bound _ _ (fun e => restore R observe tag h ht e)).trans ?_
  simp only [Fintype.card_fun,Fintype.card_fin,le_refl]
end Circuit.Transcript
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
