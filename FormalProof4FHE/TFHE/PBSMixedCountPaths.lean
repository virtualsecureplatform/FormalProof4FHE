module
public import FormalProof4FHE.TFHE.PBSArcRefine
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.MixedCount
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Letters (Alphabet)
open ShuffleSum (fibres disp preimage)

/-- A one-site increment in the two switch slots. -/
abbrev C := Fin 64
abbrev Pos := C × C

def mark (a : C) (i : Alphabet) : Pos :=
  match i.val with
  | 0 => (0,a)
  | 1 => (a,0)
  | 2 => (0,0)
  | _ => (-a,0)

theorem flip (a : C) (i : Alphabet) : mark (-a) i = -mark a i := by
  fin_cases i <;> simp [mark]

/-- Number of tuples of four-valued letters having a prescribed sum. -/
def paths : List C → Pos → ℕ
  | [], z => if z = 0 then 1 else 0
  | a::L, z => ∑ i, paths L (z - mark a i)

variable {n : ℕ} (V : Fin n → C)

theorem counts (z : Pos) :
    (preimage (mark ∘ V) z).card = paths (List.ofFn V) z := by
  induction n generalizing z with
  | zero =>
    by_cases h : z = 0
    · simp [h,preimage,disp,paths]
    simp [h,Ne.symm h,preimage,disp,paths]
  | succ n ih =>
    have he : mark ∘ V = Fin.cons (mark (V 0)) (fun i : Fin n => mark (V i.succ)) := by
      funext i
      cases i using Fin.cases <;> simp
    rw [he,ShuffleSum.counts,List.ofFn_succ,paths]
    exact Finset.sum_congr rfl fun i _ => ih (fun j => V j.succ) _

theorem bound {M : ℕ} (h : ∀ z, paths (List.ofFn V) z ≤ M) :
    fibres (mark ∘ V) M := fun z => (counts V z).trans_le (h z)
end Circuit.MixedCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
