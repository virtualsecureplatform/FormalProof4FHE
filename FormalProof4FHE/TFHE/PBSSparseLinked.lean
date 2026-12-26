module
public import FormalProof4FHE.TFHE.PBSSparseVary
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Sparse
open Double Triple.Dormant Transcript
variable (t : Twiddles) (k : Response.Fixed)
variable (f : Hybrid.Registers) (o : Op) (bs : List Op)
local notation "S" => Logged.setup k
local notation "E" => Logged.errors k
local notation "σ" => secret (Prod.fst k)
local notation "R" => Prod.fst (Prod.snd k)
local notation "T" => Prod.snd (Prod.snd k)

theorem fed_linked (hl : Fiber.linked bs.reverse) (l j : Fin bs.length)
    (h : l.val + 1 = j.val) : fed t k (issued t k f bs) l j := by
  induction bs generalizing f with
  | nil => exact Fin.elim0 l
  | cons o bs ih =>
    have hd := hl
    rw [List.reverse_cons] at hd
    have ht := Parity.reversal o bs hd
    revert h
    refine Fin.cases ?_ (fun i => ?_) l
    · intro h
      cases bs with
      | nil =>
        have hj : j.val < 1 := j.isLt
        exact (Nat.not_le_of_lt hj (show 1 ≤ j.val from Nat.le_of_eq h)).elim
      | cons a bs =>
        have he : j = (0 : Fin (a::bs).length).succ := Fin.ext h.symm
        rw [he]
        exact second_read t k f o bs a hl
    refine Fin.cases ?_ (fun b => ?_) j
    · intro hh
      exact (Nat.succ_ne_zero _ hh).elim
    intro hh u
    have he : i.val + 1 = b.val := Nat.succ.inj hh
    obtain ⟨reuse,p,a,ha⟩ := ih (next t k f o (u 0)) ht i b he (Fin.tail u)
    refine ⟨reuse,p,a,fun v => ⟨?_,?_⟩⟩
    · rw [tail,update_tail,Function.update_of_ne (Fin.succ_ne_zero i).symm]
      exact (ha v).1
    intro z
    refine Fin.cases ?_ (fun c hc => ?_) z
    · intro _;rw [head,head]
    rw [tail,tail,update_tail,Function.update_of_ne (Fin.succ_ne_zero i).symm]
    exact (ha v).2 c (Fin.succ_lt_succ_iff.mp hc)
end Circuit.Sparse
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
