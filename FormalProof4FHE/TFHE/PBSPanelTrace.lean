module
public import FormalProof4FHE.TFHE.PBSPanelSplit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Panel
open Triple.Dormant Nibble
variable (t : Twiddles) (k : Response.Fixed) (V : SwitchMasks)
open Response (attach)

def output (x : Cipher) :=
  Hybrid.ciphertext t k (Merge.frame t (attach k V) x)

def again : Op := (27,27)
abbrev earlier := Stair.program 28

variable (f : Hybrid.Registers)
def log := replay t k f (fun _ => none) earlier V

theorem output_at (m : ℕ) :
    (replay t k f (fun _ => none) (Stair.program (m+1)) V).regs m =
      output t k V (Stair.current f 0) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Stair.program,replay,Pinned.preceding]
    exact ih

theorem query : Hybrid.query (log t k V f).regs again =
    twice (output t k V (Stair.current f 0)) := by
  have hh : (log t k V f).regs 27 = output t k V (Stair.current f 0) :=
    output_at t k V f 27
  simp only [Hybrid.query,again,hh,twice]

theorem submitted :
    listed (log t k V f).log (Stair.current f 0) (fun j => Stair.current f (j.val+1)) :=
  ⟨Stair.log_entry t k f _ V 28 0 (by decide),
    fun j => Stair.log_entry t k f _ V 28 _ (Nat.succ_lt_succ j.isLt)⟩

theorem checked_first {L : HistoryLog} {c : Cipher}
    (hl : L 0 = c) (h : active c) :
    Pinned.ready locations L 0 (L 0) := by
  obtain ⟨d,_,hd⟩ := Minor.unit c h
  rw [hl]
  exact Pinned.ready_unit _ d (by simp [Nibble.silent]) (hd.symm ▸ isUnit_one)

def separate (m : Book) :=
  Pinned.passes earlier again locations m ∧ ∀ d, Nibble.silent m.log 28 d →
    coeff (Hybrid.query m.regs again) d = 0

theorem works {x c : Cipher} {R : Col → Cipher} {g : Suffix → Col} {m : Book}
    (hl : listed m.log x R) (hc : Hybrid.query m.regs again = c)
    (ha : active x) (hg : grouped c R g) (hs : supply x c g) :
    separate m := by
  have h := ready hl (columns x c R g hg hs)
  have hm := checked_first hl.1 ha
  have he : earlier.length = 28 := Stair.length _
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [Pinned.enabled,hc,he]
    exact h
  · rw [Pinned.earlier,he]
    exact fun _ => hm
  · rw [Pinned.earlier,he]
    exact fun _ => hm
  rw [hc]
  exact dependent hl (dependence c R g hg)
end Circuit.Panel
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
