module
public import FormalProof4FHE.TFHE.PBSQuarterCompare
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Quarter
open Double Triple.Dormant Transcript Harmonic
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable (v : Hybrid.Bits) (f : Hybrid.Registers) (os : List Op)
local notation "S" => Logged.setup k
local notation "E" => Logged.errors k
local notation "A" => Logged.plan t k f os.reverse
local notation "Y" => Logged.sample t k f os.reverse
local notation "J" => Sparse.issued t k f os.reverse

def selected (y : Log os.reverse.length ColumnLaw.Cell) :=
  Logged.safe t d k v f os.reverse y ∧ good (A y)

def delta := -signed S E A (selected t d k v f os) (remainder paid)

theorem selection (hn : os.length ≤ 5517) :
    Hybrid.risk t d k v f os +
      (𝔼 z, flag (selected t d k v f os (Y z))) ≤ 1 + 1/2^47 + delta t d k v f os := by
  let P := selected t d k v f os
  have ht := compare S E A P (Logged.prior t k f os.reverse)
    (by simpa) fun _ h => h.2
  have hh : Hybrid.risk t d k v f os +
      (𝔼 W, flag (P (Logged.played t k f os.reverse W))) ≤ 1 := by
    rw [Hybrid.risk,←Finset.expect_add_distrib]
    apply Finset.expect_le Finset.univ_nonempty
    intro W _
    by_cases hp : P (Logged.played t k f os.reverse W)
    · have hf := Logged.correct t d k v f os.reverse W hp.1
      rw [List.reverse_reverse] at hf
      rw [flag_true hp,flag_false hf,zero_add]
    rw [flag_false hp,add_zero]
    unfold flag;split <;> norm_num
  refine (add_le_add le_rfl ht).trans ?_
  rw [←add_sub_assoc,←add_assoc]
  exact sub_le_sub (add_le_add hh le_rfl) le_rfl
end Circuit.Quarter
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
