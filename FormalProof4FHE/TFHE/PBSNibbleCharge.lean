module
public import FormalProof4FHE.TFHE.PBSNibbleSingle
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Nibble
open Triple.Dormant
open Merge (Frame)
open Response (Fixed attach)
open Hybrid (Registers)
variable (t : Twiddles) (k : Response.Fixed)
variable (f : Registers) (os : List Op) (o : Op) (W : SwitchMasks)

variable (C : Cells) (F : Vector → ℝ) (hn : ∀ v, 0 ≤ F v)
include hn

theorem basic :
    (𝔼 V, let b := replay t k f C os V;
      flag (available b os.length o) * F (maskAt k o b V)) ≤
      ∑ v : Slot os.length, 𝔼 V, bill t k f os o C (site os.length v) (fun _ => F) V := by
  rw [←Finset.expect_sum_comm]
  apply Finset.expect_le_expect
  intro V _
  let b := replay t k f C os V
  simp only [bill,←Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (hn _)
  refine le_trans ?_ (Double.union_flags (fun v : Slot os.length => exposed (site _ v) b os.length o))
  exact monoFlag (possible b os.length o)

theorem tariff :
    (𝔼 V, let b := replay t k f C os V;
      flag (available b os.length o) * F (maskAt k o b V)) ≤
      (1 + 2048*(os.length:ℝ)) * 𝔼 v, F v := by
  refine (basic t k f os o C F hn).trans ?_
  rw [Fintype.sum_option,add_mul,one_mul]
  refine add_le_add ?_ ?_
  · have h : respects C (site os.length none) := by
      intro i j he
      simp [site,single] at he
    simpa only [Fintype.expect_const] using
      spend t k f os o C _ h (fun _ => F) (fun _ => hn)
  refine (Finset.sum_le_sum fun i _ => marginal t k f os o C _ _
    (one_cell os.length (some i)) F hn).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Fintype.card_unit,pow_one]
  exact le_of_eq (by ring)

theorem actual_mask :
    (𝔼 V, flag (available (replay t k f (fun _ => none) os V) os.length o) *
      F (seen k (Hybrid.query (Hybrid.run t k f os V) o) V)) ≤
      (1 + 2048*(os.length:ℝ)) * 𝔼 v, F v := by
  simpa only [maskAt,real] using tariff t k f os o (fun _ => none) F hn
end Circuit.Nibble
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
