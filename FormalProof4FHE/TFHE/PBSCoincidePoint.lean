module
public import FormalProof4FHE.TFHE.PBSCoincideSource
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Coincide
open Triple.Dormant Double Fiber
open Merge (Key state)
variable (t : Twiddles) (b : Fin 1 → Bool)
def anyCell (k : Key) (p : Vector × Vector) :=
  ∃ h : Fin 2048 × Fin 2048,
    meets (secret k.1) k.2.2.2 t h.1 h.2 p.2 p.1 k.2.1 k.2.2.1

theorem rerun (k : Key) (x : Inputs 1) :
    (state t b 1 k x).2 =
      Transport.angles (mask (withRing (secret k.1) k.2.1) (keyErrors k.2.2.2)
        (Double.result (secret k.1) t k.2.2.2 (source b k x) (state t b 0 k x).1 k.2.1)
        k.2.2.1) := by
  rw [Merge.transition,← Merge.code_follow]
  rfl

theorem belongs (k : Key) (x y : Inputs 1) (h : state t b 1 k x = state t b 1 k y) :
    anyCell t k (source b k x,source b k y) :=
  ⟨((state t b 0 k x).1,(state t b 0 k y).1),
    (rerun t b k x).symm.trans ((congrArg Prod.snd h).trans (rerun t b k y))⟩

variable (rows : RowLaws stock)
local notation "ν" => inputLaw rows 1

theorem conditional (k : Key) :
    ((ν).prod ν).real {p | state t b 1 k p.1 = state t b 1 k p.2} ≤
      𝔼 p, flag (anyCell t k p) := by
  have hl := (law_source b k rows).prod (law_source b k rows)
  rw [← uniform_mean,uniform_prod,← hl.hasLaw.measureReal_eq (p := anyCell t k)
    ((Set.to_countable _).measurableSet)]
  exact measureReal_mono fun p hp => belongs t b k p.1 p.2 hp

theorem integrate :
    ((Merge.keys rows).prod ((ν).prod ν)).real
      {w | state t b 1 w.1 w.2.1 = state t b 1 w.1 w.2.2} ≤
      𝔼 p, (Merge.keys rows).real {k | anyCell t k p} := by
  rw [Merge.split (Merge.keys rows) ((ν).prod ν) (fun k p => state t b 1 k p.1 = state t b 1 k p.2),
    Merge.exchange _ (anyCell t)]
  exact Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (conditional t b rows k) measureReal_nonneg
end Circuit.Coincide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
