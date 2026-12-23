module
public import FormalProof4FHE.TFHE.PBSLoggedFrame
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Logged
open Triple.Dormant Hybrid Transcript
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable (v : Bits) (f : Registers) (o : Op)
local notation "S" => setup k
local notation "E" => errors k

abbrev Cells (bs : List Op) := Log bs.length ColumnLaw.Cell

/-- Here the list is in execution order. The same logged ciphertext is
read at every use of one register, even at a repeated operand. -/
def plan (f : Registers) : (bs : List Op) → Cells bs → Fin bs.length → Cipher
  | [], _ => Fin.elim0
  | o::bs, y => Fin.cons (Hybrid.query f o)
      (plan (advance t k f (y 0)) bs (Fin.tail y))

def safe (v : Bits) (f : Registers) : (bs : List Op) → Cells bs → Prop
  | [], _ => True
  | o::bs, y => acceptsFrame t d k v f o (y 0) ∧
      safe (Hybrid.update v o) (advance t k f (y 0)) bs (Fin.tail y)

theorem prior (bs : List Op) : Prior (plan t k f bs) := by
  induction bs generalizing f with
  | nil => intro _ _ i;exact Fin.elim0 i
  | cons o bs ih =>
    intro y z i h
    revert h
    refine Fin.cases ?_ (fun j => ?_) i
    · intro _;simp only [plan,Fin.cons_zero]
    intro h
    have hj := h 0 (Fin.succ_pos j)
    simp only [plan,Fin.cons_succ,hj]
    exact ih _ _ _ _ fun l hl => h l.succ (Fin.succ_lt_succ_iff.mpr hl)

def played (bs : List Op) (W : SwitchMasks) :=
  ColumnLaw.rotation S E (plan t k f bs) W

def sample (bs : List Op) (us : Fin bs.length → Vector) :=
  Transcript.fresh (plan t k f bs) (ColumnLaw.observe S E) us

def covered (bs : List Op) (δ : ℝ) (y : Cells bs) :=
  ColumnLaw.covered S E (plan t k f bs y) y δ
end Circuit.Logged
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
