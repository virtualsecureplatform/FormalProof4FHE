module
public import FormalProof4FHE.TFHE.PBSExpansionNumber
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

structure Ready (t : Term n) (l : List (Term n)) : Prop where
  member : ∀ z ∈ l, z ∈ nodes t
  pairwise : l.Pairwise fun x y => priority t y ≤ priority t x
  unique : l.Nodup
  linked : ∀ z ∈ l, ∀ v, below v z → known l v

theorem ready : Ready t (schedule t) := by
  refine ⟨fun x hx => (listed t x).mp hx,sorted t,distinct t,?_⟩
  intro z hz v hv
  by_cases he : depth v = 0
  · exact .inl he
  exact .inr ((listed t v).mpr (children t v z (Nat.pos_of_ne_zero he) ((listed t z).mp hz) hv))

theorem inputs (h : Ready t (u::l)) (hx : below x u) : known l x := by
  have hm : u ∈ u::l := List.mem_cons_self
  exact shrink u x l (h.linked u hm x hx)
    (fun he => (earlier t x u (h.member u hm) hx).ne (congrArg _ he))

theorem detached (h : Ready t (u::l)) (hx : x ∈ l) (hy : below y x) : y ≠ u :=
  fun he => (earlier t y x (h.member x (List.mem_cons_of_mem _ hx)) hy).not_ge
    (he.symm ▸ (List.pairwise_cons.mp h.pairwise).1 x hx)

theorem tail (h : Ready t (u::l)) : Ready t l := by
  refine ⟨fun z hz => h.member _ (List.mem_cons_of_mem _ hz),
    (List.pairwise_cons.mp h.pairwise).2,(List.nodup_cons.mp h.unique).2,?_⟩
  intro x hx y hy
  exact shrink u y l (h.linked _ (List.mem_cons_of_mem _ hx) _ hy)
    (detached t u x y l h hx hy)

def op (l : List (Term n)) (x : Term n) :=
  (address l (left x),address l (right x))

def edges (l : List (Term n)) := l.map (op l)

theorem head_input (h : Ready t (u::l)) :
    op (u::l) u = op l u := by
  have hp := (internal t u (h.member _ List.mem_cons_self))
  have hl := (descent (left u) u hp (.inl rfl)).ne
  have hr := (descent (right u) u hp (.inr rfl)).ne
  rw [op,op,address,address,ite_eq_right (fun he => hl (congrArg _ he)),
    ite_eq_right (fun he => hr (congrArg _ he))]

theorem separate (h : Ready t (u::l)) :
    edges (u::l) = op l u :: edges l := by
  rw [edges,edges,List.map_cons,head_input t _ _ h]
  congr 1
  apply List.map_congr_left
  intro x hx
  rw [op,op,address,address,ite_eq_right (detached t u x _ l h hx (.inl rfl)),
    ite_eq_right (detached t u x _ l h hx (.inr rfl))]

theorem lengths : (edges l).length = l.length := List.length_map _

theorem legal (h : Ready t l) : Program.legal (n+1) (edges l) := by
  induction l with
  | nil => exact trivial
  | cons u l ih =>
    rw [separate t u l h,Program.legal,lengths]
    exact ⟨⟨bound _ _,bound _ _⟩,ih (tail t u l h)⟩
end Circuit.Expansion
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
