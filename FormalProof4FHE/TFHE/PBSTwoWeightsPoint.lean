module
public import FormalProof4FHE.TFHE.PBSTwoWeightsCompare
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.TwoWeights
open Double Triple.Dormant Transcript Harmonic
variable (w : Weight)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable (v : Hybrid.Bits) (f : Hybrid.Registers) (os : List Op)
local notation "S" => Logged.setup k
local notation "E" => Logged.errors k
local notation "A" => Logged.plan t k f os.reverse
local notation "Y" => Logged.sample t k f os.reverse
local notation "J" => Sparse.issued t k f os.reverse

def selected (y : Log os.reverse.length ColumnLaw.Cell) :=
  Logged.safe t d k v f os.reverse y ∧ ¬heavy w (A y)

theorem selection :
    Hybrid.risk t d k v f os +
      (𝔼 z, flag (selected w t d k v f os (Y z))) ≤ 1 + 1/2^47 := by
  let P := selected w t d k v f os
  have ht := compare w S E A P (Logged.prior t k f os.reverse) fun _ h => h.2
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
  rw [←add_assoc]
  exact add_le_add hh le_rfl

theorem point :
    Hybrid.risk t d k v f os ≤
      (1-Hybrid.weight t d k v f os (fun _ => 1)) +
        (𝔼 u, flag (heavy w (J u))) + 1/2^47 := by
  have hx (u) : flag (Logged.safe t d k v f os.reverse (Y u)) ≤
      flag (selected w t d k v f os (Y u)) + flag (heavy w (J u)) :=
    flag_union fun h => or_iff_not_imp_right.mpr fun he => ⟨h,he⟩
  have he := Finset.expect_le_expect (s := Finset.univ) fun u _ => hx u
  rw [Logged.survival,List.reverse_reverse,Finset.expect_add_distrib] at he
  linarith only [he,selection w t d k v f os]
end Circuit.TwoWeights
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
