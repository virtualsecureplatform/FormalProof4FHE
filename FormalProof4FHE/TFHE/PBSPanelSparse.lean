module
public import FormalProof4FHE.TFHE.PBSPanelWitness
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Panel
open Triple.Dormant Nibble
variable (t : Twiddles) (q : Secret) (r : RowWords) (bits : Bits) (e : Noise)
local notation "K" => fun R : RingTape => ((q,R,r) : Response.Fixed)

def thin (R : RingTape) (V : SwitchMasks) :=
  Four.sparse (twice (returned t ((K) R) V bits e))

theorem risk (R : RingTape) :
    (𝔼 V, flag (thin t q r bits e R V)) ≤ 𝔼 u, flag (Four.anySparse (secret q) t r u R) := by
  let k := (K) R
  let a := initial k bits e
  have ha : active a := active_first _ _ _
  change (𝔼 V, flag (Four.sparse (Merge.follow t (Merge.frame t (Response.attach k V) a) q R r))) ≤ _
  rw [Response.integrate t k a ha (fun z _ => flag (Four.sparse (Merge.follow t z q R r)))]
  simp only [Fintype.expect_const]
  refine Finset.expect_le_expect fun u _ => monoFlag fun h => ?_
  let p := Response.target k a u
  have he : p = (p.1,Transport.angles u) := Prod.ext rfl (Response.target_angles k a ha u)
  refine ⟨p.1,?_⟩
  rw [←Merge.code_follow]
  rw [←he]
  exact h

theorem sparse_bound :
    (𝔼 R, 𝔼 V, flag (thin t q r bits e R V)) ≤ 1/2^47 := by
  refine le_trans (Finset.expect_le_expect fun R _ => risk t q r bits e R) ?_
  rw [Finset.expect_comm]
  exact Four.sparse_cells _ _ _
end Circuit.Panel
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
