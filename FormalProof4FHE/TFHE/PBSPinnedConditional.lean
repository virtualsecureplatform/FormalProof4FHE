module
public import FormalProof4FHE.TFHE.PBSPinnedChoice
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Pinned
open Triple.Dormant Nibble
open Merge (Frame)
open Response (Fixed attach)
open Hybrid (Registers)
variable (t : Twiddles) (k : Response.Fixed)
variable (f : Registers) (os : List Op) (o : Op) (W : SwitchMasks)
variable {ι : Type} (P : ι → ℕ) (C : Cells)
open scoped Classical

/-- There is no union bound over direction witnesses or their assignment
to stages. The witnesses can be selected after observing the log. -/
theorem condition (hc : supported P C) (F : Book → Vector → ℝ) :
    (𝔼 V, let b := replay t k f C os V; flag (enabled P os.length o b) * F b (maskAt k o b V)) =
      𝔼 V, let b := replay t k f C os V; flag (enabled P os.length o b) * 𝔼 v, F b v := by
  apply on_books (replay t k f C os) (enabled P os.length o)
    (fun V => F (replay t k f C os V) (maskAt k o (replay t k f C os V) V))
    (fun V => 𝔼 v, F (replay t k f C os V) v)
  intro b hb
  obtain ⟨J,hj,hx⟩ := (enabled_iff o P os.length b).mp hb
  have shrink (a : Book) (z : ℝ) :
      flag (exposed J a os.length o) * (flag (a = b) * z) = flag (a = b) * z := by
    by_cases he : a = b
    · subst a
      rw [flag_true hx,one_mul]
    rw [flag_false he,zero_mul,mul_zero]
  have h := Nibble.conditional t k f os o C J (hc J hj) (fun a v => flag (a = b) * F a v)
  simp only [←Finset.mul_expect,shrink] at h
  exact h
end Circuit.Pinned
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
