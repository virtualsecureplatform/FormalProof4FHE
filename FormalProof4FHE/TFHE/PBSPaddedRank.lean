module
public import FormalProof4FHE.TFHE.PBSPaddedDetect
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Padded
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Hybrid (Registers Bits)
variable (t : Twiddles) (d : ℕ) {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op) (tail : List Op)

open Chronology (graph)
local notation "G" => List.toFinset (graph n os)
local notation "D" => Cone.distinct n os
local notation "F" => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t d os))

theorem rank (h : (graph n os).Nodup) {b : ℝ} (hb : 0 ≤ b) (hc : budget G b) :
    (stockLaw rows (n+1)).real (Set.ofPred (Fiber.broke bits t os)) ≤ b := by
  apply Gates.average _ _ hb
  intro k
  rw [← (Layer.reordered rows (n+1)).measureReal_eq (p := fun z => Fiber.broke bits t os (k,z))
    ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ hb
  rintro ⟨e,r⟩
  rw [uniform_mean,← Finset.univ_product_univ,Finset.expect_product]
  have hu := count bits k t e r os h hc
  simp only [Chronology.Masks,← Finset.univ_product_univ,Finset.expect_product] at hu ⊢
  rw [Finset.expect_comm] at hu
  exact hu

theorem first_loss (h : (graph n os).Nodup) (hg : os.length ≤ 1356) :
    (stockLaw rows (n+1)).real (Set.ofPred (Fiber.broke bits t os)) ≤
      os.length * (1/2^68) := by
  have he : (G).card = os.length := by
    rw [List.toFinset_card_of_nodup h,Chronology.graph_length]
  apply rank t bits rows os h (by positivity)
  intro σ _ _ w hw
  have hh : Slope.admit G 0 := ⟨by decide,he.trans_le hg,
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (he.trans_le hg)⟩
  refine (Slope.estimate _ w G 0 rfl (fun p hp =>
    (Chronology.graph_ok n os p (List.mem_toFinset.mp hp)).1) hw hh).trans_eq ?_
  rw [Slope.reserve,he]

theorem short {p q : ℕ} (H : Hybrid.Budget d p q) (hg : (D).length ≤ 1356) :
    F ≤ (D).length * (1/2^68 + 1/2^p) := by
  refine (measureReal_mono (Profile.compact bits t H.low os)).trans ?_
  exact Forward.joint t d bits rows _ H (first_loss t bits rows _ (Chronology.distinct n os) hg)

theorem joint {p q : ℕ} (H : Hybrid.Budget d p q) (hp : 69 ≤ p) (hg : (D).length ≤ 1356) :
    F ≤ 1/2^57 := by
  have hn : ((D).length:ℝ) ≤ 1356 := by exact_mod_cast hg
  refine (short t d bits rows os H hg).trans ?_
  have he : (1:ℝ)/2^p ≤ 1/2^69 := by gcongr;norm_num
  exact (mul_le_mul hn (add_le_add le_rfl he) (by positivity) (by positivity)).trans
    (by norm_num)

theorem circuit55 (hg : (D).length ≤ 1356) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 55 os)) ≤ 1/2^57 :=
  joint t 55 bits rows os Hybrid.budget55 (by decide) hg
end Circuit.Padded
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
