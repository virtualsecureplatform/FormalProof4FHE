module
public import FormalProof4FHE.TFHE.PBSQuarterSelection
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

theorem excluded (u : Fin os.reverse.length → Vector) :
    flag (Logged.safe t d k v f os.reverse (Y u)) ≤
      flag (selected t d k v f os (Y u)) +
      (flag (Prefix.lost (J u)) + flag (Sparse.small (J u) 922)) := by
  let c := J u
  refine le_trans (b := flag (selected t d k v f os (Y u)) +
    flag (Prefix.lost c ∨ Sparse.small c 922)) ?_ (add_le_add le_rfl (flag_union id))
  apply flag_union
  intro h
  refine or_iff_not_imp_right.mpr fun he => ?_
  obtain ⟨ha,hb⟩ := not_or.mp he
  exact ⟨h,Prefix.extend t os.reverse d u h ha,hb⟩

theorem point (hn : os.length ≤ 5517) :
    Hybrid.risk t d k v f os ≤
      (1-Hybrid.weight t d k v f os (fun _ => 1)) +
        ((𝔼 u, flag (Prefix.lost (J u))) + (𝔼 u, flag (Sparse.small (J u) 922))) +
          1/2^47 + delta t d k v f os := by
  have he := Finset.expect_le_expect (s := Finset.univ)
    fun u _ => excluded t d k v f os u
  rw [Logged.survival,List.reverse_reverse,Finset.expect_add_distrib,
    Finset.expect_add_distrib] at he
  linarith only [he,selection t d k v f os hn]
end Circuit.Quarter
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
