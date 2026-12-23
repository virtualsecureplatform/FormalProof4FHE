module
public import FormalProof4FHE.TFHE.PBSNibbleFixed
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

open scoped Classical

def pick (J : Sites) (b : Book) (n : ℕ) (o : Op) : Directions :=
  if h : exposed J b n o then h.choose else 0

theorem picked (b : Book) (n : ℕ) (h : exposed J b n o) :
    eligible J (pick J b n o) b n o := by
  rw [pick,dite_eq_left h]
  exact h.choose_spec

def revise (J : Sites) (b : Book) (n : ℕ) (o : Op) (u : Draw) (W : SwitchMasks) :=
  if exposed J b n o then W + batch (pick J b n o) (displacement k J b.log W u) else W

def action (C : Cells) (J : Sites) (u : Draw) (W : SwitchMasks) :=
  revise k J (replay t k f C os W) os.length o u W

theorem unchanged_log (hc : respects C J) :
    replay t k f C os (action t k f os o C J u W) = replay t k f C os W := by
  rw [action,revise]
  split
  next h => exact invariant t k f os o W C J _ u hc (picked o J _ _ h)
  rfl

theorem undo (b : Book) (n : ℕ) {V : SwitchMasks}
    (h : revise k J b n o u W = revise k J b n o u V) : W = V := by
  unfold revise at h
  split at h
  next he =>
    have hp := picked o J b n he
    have hd := compensate k W J _ _ u hp.1 hp.2.2.1 hp.2.1 h
    rw [hd] at h
    exact add_right_cancel h
  exact h

def perm (hc : respects C J) (u : Draw) : Equiv.Perm SwitchMasks :=
  Equiv.ofBijective (action t k f os o C J u) (Finite.injective_iff_bijective.mp (by
    intro A B h
    have he := (unchanged_log t k f os o A C J u hc).symm.trans
      ((congrArg (replay t k f C os) h).trans (unchanged_log t k f os o B C J u hc))
    unfold action at h
    rw [he] at h
    exact undo k o A J u _ _ h))
end Circuit.Nibble
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
