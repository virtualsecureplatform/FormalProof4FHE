module
public import FormalProof4FHE.TFHE.PBSNibbleSection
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
open Double (red red_unit)
variable (b : Book) (n : ℕ) (o : Op)
local notation "X" => Hybrid.query b.regs o

theorem single_exposed {j : Option ℕ} {d : Direction} (hj : touches b n j d)
    (hd : IsUnit (coeff X d)) (h : responds b n o 16) :
    exposed (single j) b n o := by
  obtain ⟨e,hs,he⟩ := h
  refine ⟨combine d e,?_,?_,?_,gain b o d e hd he⟩
  · intro i l m hi hl
    by_cases h : i = 0
    · by_cases h' : l = 0
      · exact h.trans h'.symm
      simp [single,h'] at hl
    simp [single,h] at hi
  · intro i l hi
    by_cases h : i = 0
    · exact hj.1 _ (by simpa only [single,h,ite_true] using hi)
    simp [single,h] at hi
  intro i l hl
  by_cases h : i = 0
  · simp only [h,combine,single,ite_true,hj.2 l hl]
  rw [coefficient _ _ _ i h,hs l hl,mul_zero]
  simp [single,h]

abbrev Slot (n : ℕ) := Option (Fin n)
def site (v : Slot n) := single (v.map Fin.val)

def available :=
  full b.log n ∧ active X ∧ responds b n o 16

/-- One previous low digit suffices in addition to a direction for a
stride of sixteen. The current request need not admit a stride of four. -/
theorem possible (h : available b n o) : ∃ v, exposed (site n v) b n o := by
  obtain ⟨j,d,hj,hd⟩ := unit_exists b n o h.1 h.2.1
  have hx := single_exposed b n o hj hd h.2.2
  cases j with
  | none => exact ⟨none,hx⟩
  | some j => exact ⟨some ⟨j,hj.1 _ rfl⟩,hx⟩

theorem one_cell (v : Slot n) :
    covers (site n v) (fun _ : Unit => (v.map Fin.val).getD 0) := by
  intro i j hi
  by_cases h : i = 0
  · simp only [site,single,h,ite_true] at hi
    exact ⟨(),by simp [hi]⟩
  simp [site,single,h] at hi
end Circuit.Nibble
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
