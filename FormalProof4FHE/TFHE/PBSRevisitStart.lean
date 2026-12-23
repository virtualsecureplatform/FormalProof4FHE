module
public import FormalProof4FHE.TFHE.PBSRevisitAdvance
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Revisit
open Triple.Dormant
open Merge (Key Frame advanceState)
open Backward (fits bad allowed danger mass from_keys)
variable (rows : RowLaws stock) (t : Twiddles) (z : Frame)
local notation "μ" => Merge.keys rows
set_option exponentiation.threshold 8192

variable {d : ℕ} (a : Key)

def initial (a : Key) (z : Frame) :=
  ActiveKey (secret a.1) ∧ ∃ i, Backward.fits t 42 a z i ∧
    ¬Backward.fits t 55 a (advanceState t a z) (Gate.nand.truth i i)

theorem initial_le : mass μ (initial t) ≤ 1/2^124 := by
  have h := Compensated.reference55.2 rows t
  rw [from_keys]
  refine le_trans ?_ ((add_le_add (h false) (h true)).trans (by norm_num))
  rw [←Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun z _ =>
    (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  rintro k ⟨ha,i,hi,hf⟩
  cases i
  · exact Or.inl ⟨ha,hi,hi,hf⟩
  exact Or.inr ⟨ha,hi,hi,hf⟩

theorem heavy_mass : mass μ (fun a (_ : Frame) => heavy a) ≤ 1/2^896 := by
  rw [from_keys,Fintype.expect_const]
  exact heavy_le rows

/-- A safe next result rules out a first failure at this state even if
the state can be reached by a different history. -/
theorem later (hd : 42 ≤ d) (hh : d ≤ 55) {j : ℕ} {i : Bool}
    (hi : Backward.fits t d a z i)
    (hn : Backward.fits t 55 a (advanceState t a z) (Gate.nand.truth i i))
    (h : danger t d (j+1) a z) :
    danger t d j a (advanceState t a z) := by
  rw [Backward.danger,Backward.reach] at h
  have hf : ¬Backward.bad t d a z := by
    rintro ⟨_,b,hb,hn'⟩
    rw [Backward.truth t hd hb hi] at hn'
    exact hn' (Radius.shrink (by omega) hh hn)
  exact (h.resolve_left hf).2
end Circuit.Revisit
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
