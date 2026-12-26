module
public import FormalProof4FHE.TFHE.PBSNibblePinned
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
variable (C : Cells) (J : Sites) (D : Directions) (L : HistoryLog) (u : Draw)

theorem fixed_log {n : ℕ} (hc : respects C J) (hd : disjoint J) (he : entries J D L n)
    (hn : os.length ≤ n) (hl : ∀ j, j < os.length → L j = (replay t k f C os W).log j) :
    replay t k f C os (W + batch D (displacement k J L W u)) = replay t k f C os W := by
  induction os with
  | nil => rfl
  | cons a l ih =>
    have hlt : l.length < n := by simp only [List.length_cons] at hn;omega
    have hup (j) (hj : j < l.length) : L j = (replay t k f C l W).log j := by
      have hh := hl j (by simp only [List.length_cons];omega)
      simpa only [replay,write,Function.update_of_ne hj.ne] using hh
    have hq : L l.length = Hybrid.query (replay t k f C l W).regs a := by
      simpa only [replay,write,Function.update_self] using hl l.length
        (by simp only [List.length_cons];omega)
    have hp := pinned t k W C J D L u hc hd he l.length hlt
    rw [hq] at hp
    rw [replay,replay,ih hlt.le hup]
    simp only [write,hp]

theorem invariant (hc : respects C J)
    (h : eligible J D (replay t k f C os W) os.length o) :
    replay t k f C os (W + batch D (displacement k J (replay t k f C os W).log W u)) =
      replay t k f C os W :=
  fixed_log t k f os W C J D _ u hc h.1 h.2.2.1 le_rfl (fun _ _ => rfl)
end Circuit.Nibble
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
