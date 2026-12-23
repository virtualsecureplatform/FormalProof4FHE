module
public import FormalProof4FHE.TFHE.PBSRootedOrigin
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Rooted
open Double Triple.Dormant
open Cone (Slice rename includeGate demand slice)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (d : ℕ)
variable (rows : RowLaws stock)
variable (os : List Op) (o : Op)
local notation "J" => slice n os [Prod.fst o,Prod.snd o]
local notation "C" => Slice.code (slice n (o::os) [0])

local notation "P" => stockLaw rows (n+1)
local notation "F" => fun ps => Set.ofPred (Tilt.failure bits t d ps)
variable {p q e b m r : ℕ}

theorem payment (H : Hybrid.Budget d p q) :
    Forward.weight t d bits rows os o [] ≤ 1/2^p := by
  refine (Forward.pays t d bits rows os o []).trans ?_
  refine ((Hybrid.payment_bound t d bits rows os o []).trans (H.enough t bits rows os o)).trans ?_
  split
  · exact le_rfl
  have hh := H.finer
  gcongr
  norm_num

theorem last (H : Hybrid.Budget d p q) {x : ℝ}
    (hk : (P).real (Set.ofPred (Fiber.broke bits t (o::os))) ≤ x) :
    (P).real (F (o::os)) ≤ (P).real (F os) + 1/2^p + x := by
  rw [Forward.partition,Forward.step t d bits rows os H.low o []]
  refine add_le_add (add_le_add ?_ (payment bits t d rows os o H))
    ((Forward.rank t d bits rows _).trans hk)
  exact measureReal_mono fun _ h => h.1

theorem taken (v : Batch (n+1)) (h : Tilt.failure bits t d (o::os) v) :
    Tilt.failure bits t d os v ∨ Tilt.failure bits t d C v := by
  obtain ⟨i,hi,hn⟩ := h
  cases i with
  | zero => exact Or.inr (locate (o::os) bits t d [0] v
      ⟨0,List.mem_cons_self,hi,hn⟩)
  | succ i => exact Or.inl ⟨i,Nat.lt_of_succ_lt_succ hi,hn⟩

theorem before (v : Batch (n+1)) (h : Tilt.failure bits t d (J).code v) :
    Tilt.failure bits t d os v ∧ Tilt.failure bits t d C v := by
  refine ⟨origin bits t d os _ v h,?_⟩
  rw [root,includeGate]
  split
  · exact h
  exact begins bits t d _ _ v h
end Circuit.Rooted
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
