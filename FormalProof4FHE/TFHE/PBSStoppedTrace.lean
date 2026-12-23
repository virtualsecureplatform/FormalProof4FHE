module
public import FormalProof4FHE.TFHE.PBSHybridStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Stopped
open Triple.Dormant Hybrid
open Merge (Frame)
open Hybrid (Bits Registers)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed) (v : Bits) (f : Registers)

abbrev Log := List (Cipher × Frame)

open Classical in
/-- The list ends at the first error, or when the program ends.
Instructions are stored newest first, as in the evaluator. -/
def trace (W : SwitchMasks) : List Op → Log
  | [] => []
  | o::os =>
    let prev := trace W os
    let g := Hybrid.run t k f os W
    if Hybrid.fails t d k v f os W then prev
    else (Hybrid.query g o,Hybrid.frame t k g o W)::prev

theorem cons (W : SwitchMasks) (os : List Op) (o : Op) :
    Hybrid.fails t d k v f (o::os) W ↔ Hybrid.fails t d k v f os W ∨
      ¬Hybrid.right d k (Hybrid.update (logic v os) o) (Hybrid.step t k (Hybrid.run t k f os W) o W) 0 := by
  rw [Hybrid.fails,Hybrid.fails,List.length_cons,run_cons,logic_cons]
  constructor
  · rintro ⟨i,hi,hh⟩
    cases i with
    | zero => exact Or.inr hh
    | succ i => exact Or.inl ⟨i,by omega,hh⟩
  rintro (⟨i,hi,hh⟩|hh)
  · exact ⟨i+1,by omega,hh⟩
  exact ⟨0,by omega,hh⟩

def covers (r : Log) (a : Direction) :=
  ∀ x ∈ r, coeff x.1 a = 0

theorem stationary (g : Registers) (o : Op) (W : SwitchMasks) (a : Direction) (u : Vector)
    (h : coeff (Hybrid.query g o) a = 0) :
    Hybrid.frame t k g o (W + move a u) = Hybrid.frame t k g o W := by
  rw [Hybrid.frame,Hybrid.frame,← Response.read_eq,← Response.read_eq]
  rw [unchanged _ _ _ _ a u h]
end Circuit.Stopped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
