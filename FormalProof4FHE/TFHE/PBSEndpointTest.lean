module
public import FormalProof4FHE.TFHE.PBSLogLimitStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Endpoint
open Triple.Dormant Hybrid Transcript
open Logged (Cells played sample)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable (v : Bits) (f : Registers) (o : Op) (bs : List Op)
local notation "S" => Logged.setup k
local notation "E" => Logged.errors k

def rightNow (y : ColumnLaw.Cell) :=
  Hybrid.right d k (Hybrid.update v o) (Logged.advance t k f y) 0

/-- All outputs on a prescribed list of frames, including any gate
with an inactive request. The list is in order of evaluation. -/
def clean (v : Bits) (f : Registers) : (bs : List Op) → Cells bs → Prop
  | [], _ => True
  | o::bs, y => rightNow t d k v f o (y 0) ∧
      clean (Hybrid.update v o) (Logged.advance t k f (y 0)) bs (Fin.tail y)

/-- The first wrong output or strict radius miss is exactly at the end
of this prefix. No condition is imposed on any later request. -/
def first (v : Bits) (f : Registers) : (bs : List Op) → Cells bs → Prop
  | [], _ => False
  | o::bs, y => if bs = [] then ¬ rightNow t d k v f o (y 0) else
      rightNow t d k v f o (y 0) ∧
        first (Hybrid.update v o) (Logged.advance t k f (y 0)) bs (Fin.tail y)

theorem sufficient (y : Cells bs) :
    Logged.safe t d k v f bs y → clean t d k v f bs y := by
  induction bs generalizing v f with
  | nil => simp [clean]
  | cons a bs ih =>
    rw [Logged.safe,clean]
    exact fun h => ⟨h.1.2,ih _ _ _ h.2⟩

theorem real_iff (W : SwitchMasks) :
    ¬clean t d k v f bs (played t k f bs W) ↔ Hybrid.fails t d k v f bs.reverse W := by
  induction bs generalizing v f with
  | nil => simp [clean,Hybrid.fails]
  | cons a bs ih =>
    change ¬clean t d k v f (a::bs) (Logged.unfoldWith t k f (a::bs)
      (fun _ c => mask S E c W)) ↔ _
    rw [Logged.sequence,clean,List.reverse_cons,Hybrid.split]
    simp only [Fin.cons_zero,Fin.tail_cons,rightNow,Logged.actual,not_and_or]
    exact or_congr Iff.rfl (ih _ _)
end Circuit.Endpoint
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
