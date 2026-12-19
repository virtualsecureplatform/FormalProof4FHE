module
public import FormalProof4FHE.TFHE.PBSPairedApply
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Paired
open Triple.Dormant Energy
open Merge (Key state intended)
variable (rows : RowLaws stock) (t : Twiddles) (b c : Fin 1 → Bool)
   (m n : ℕ) (d : ℕ)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1

/-- Each arm is a self-NAND chain on its own encrypted primary.
Both arms and the last NAND use the same evaluation key. -/
def read (a : Key) (x : Inputs 1) :=
  wires (secret a.1) t (Circuit.inputs b a.1 x) (chain (m+1)) a.2 0

def finalGate (w : Edge.Runs) :=
  nand (withRing (secret w.1.1) w.1.2.1) w.1.2.2.1 t w.1.2.2.2
    (read t b m w.1 w.2.1) (read t c n w.1 w.2.2)

theorem evaluated (w : Edge.Runs) :
    finalGate t b c m n w =
      Renewal.transition t (state t b m w.1 w.2.1) (state t c n w.1 w.2.2) w.1 := by
  rw [finalGate,read,read,Merge.wire,Merge.wire,Renewal.transition,←Merge.reconstruct,
    Interior.combined,nand_eq]
  rfl

def failure (w : Edge.Runs) :=
  Tilt.failure b t d (chain (m+1)) (Merge.plug (w.1,w.2.1)) ∨
  Tilt.failure c t d (chain (n+1)) (Merge.plug (w.1,w.2.2)) ∨
  ¬Tilt.wordOK d (secret w.1.1) (finalGate t b c m n w)
    (Gate.nand.truth (intended b m) (intended c n))

def incident :=
  bad (fun _ _ => True) (fun _ _ => True) (state t b m) (state t c n)
    t (intended b m) (intended c n) (d := d) id

theorem witness (hd : 42 ≤ d) (w : Edge.Runs) (h : failure t b c m n d w) :
    Tilt.failure b t d (chain (m+1)) (Merge.plug (w.1,w.2.1)) ∨
    Tilt.failure c t d (chain (n+1)) (Merge.plug (w.1,w.2.2)) ∨
    ¬ActiveKey (secret w.1.1) ∨ incident t b c m n d w := by
  by_cases left : Tilt.failure b t d (chain (m+1)) (Merge.plug (w.1,w.2.1))
  · exact Or.inl left
  refine Or.inr ?_
  by_cases right : Tilt.failure c t d (chain (n+1)) (Merge.plug (w.1,w.2.2))
  · exact Or.inl right
  refine Or.inr (or_iff_not_imp_left.mpr fun ha =>
    ⟨⟨trivial,trivial⟩,not_not.mp ha,?_,?_,?_⟩)
  · exact Radius.shrink (by decide : 0 < 42) hd (not_not.mp fun hm =>
      left ((Merge.missed t b hd _ _ _).mpr ⟨m,by omega,hm⟩))
  · exact Radius.shrink (by decide : 0 < 42) hd (not_not.mp fun hm =>
      right ((Merge.missed t c hd _ _ _).mpr ⟨n,by omega,hm⟩))
  have he := (h.resolve_left left).resolve_left right
  rw [evaluated,Profile.word hd] at he
  exact he
end Circuit.Paired
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
