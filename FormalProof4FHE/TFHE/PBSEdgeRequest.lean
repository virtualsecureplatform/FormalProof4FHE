module
public import FormalProof4FHE.TFHE.PBSEdgeFamily
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Edge
open Triple.Dormant Double Fiber
open Merge (Key state)
variable (t : Twiddles) (b : Fin 1 → Bool)

def branch (a : Key) (x : Inputs 1) :=
  Merge.result t a (state t b 0 a x)
def next (a : Key) (x : Inputs 1) :=
  let c := branch t b a x
  Native.combine .nand c c

theorem child (a : Key) (x : Inputs 1) :
    branch t b a x = out (withRing (secret a.1) a.2.1)
      ⟨(x.1 0).2,Shared.Circuit.source b 0,x.2 0,none⟩ (x.1 0).1 t a.2.2.2 a.2.2.1 := by
  rw [branch,← Merge.wire]
  rfl

theorem projected (a : Key) (x : Inputs 1) :
    (state t b 1 a x).2 =
      Transport.angles (mask (withRing (secret a.1) a.2.1) (keyErrors a.2.2.2)
        (next t b a x) a.2.2.1) := by
  rw [Merge.transition]
  rfl

theorem generated (a : Key) (x : Inputs 1) :
    next t b a x = Double.result (secret a.1) t a.2.2.2 (Coincide.source b a x)
      (state t b 0 a x).1 a.2.1 := by
  rw [←Merge.code_follow]
  rfl

abbrev Runs := Key × Inputs 1 × Inputs 1

def encounter (w : Runs) :=
  Coincide.same (withRing (secret w.1.1) w.1.2.1) w.1.2.2.2
    (next t b w.1 w.2.1) (next t b w.1 w.2.2) w.1.2.2.1
def distinct (w : Runs) :=
  Coincide.either (next t b w.1 w.2.1) (next t b w.1 w.2.2)
def tied (w : Runs) := encounter t b w ∧ ¬distinct t b w
def separate (w : Runs) := encounter t b w ∧ distinct t b w

theorem taken (k : Key) (x y : Inputs 1) (h : tied t b (k,x,y)) :
    exceptionalPair t k (Coincide.source b k x,Coincide.source b k y) := by
  apply or_iff_not_imp_left.mpr
  intro hn
  refine ⟨((state t b 0 k x).1,(state t b 0 k y).1),?_⟩
  simp only [residual,← generated]
  exact ⟨h.1,h.2,hn⟩

theorem classification (w : Runs) (h : state t b 1 w.1 w.2.1 = state t b 1 w.1 w.2.2) :
    separate t b w ∨ tied t b w := by
  have he : encounter t b w :=
    (projected t b w.1 w.2.1).symm.trans ((congrArg Prod.snd h).trans (projected t b w.1 w.2.2))
  by_cases hs : distinct t b w
  · exact Or.inl ⟨he,hs⟩
  exact Or.inr ⟨he,hs⟩
end Circuit.Edge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
