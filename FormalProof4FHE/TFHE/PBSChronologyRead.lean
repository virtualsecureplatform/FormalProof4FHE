module
public import FormalProof4FHE.TFHE.PBSChronologyNumber
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Chronology
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
def read (f : ℕ → Cipher) (p : Op) := Native.combine .nand (f p.1) (f p.2)

variable {n : ℕ} (s : Setup stock) (t : Twiddles) (input : ℕ → Cipher) (w : Sample)
  (hu : ∀ j, input (j%(n+1)) = input j)

include hu in
theorem lookup (os : List Op) (j : ℕ) :
    wire s t input w (n+1) os (number n os.length j) = wires s t input os w j := by
  induction os generalizing j with
  | nil =>
    have hh : j%(n+1) < n+1 := Nat.mod_lt _ (by omega)
    simp only [wire,List.length_nil,number,Program.index,hh,↓reduceIte,zero_add,wires,execute,hu]
  | cons p ps ih =>
    cases j with
    | zero => rw [List.length_cons,number,Chronology.newest]
    | succ j =>
      rw [List.length_cons,number,old _ _ _ _ _ _ _ _ (below _ _ _),ih]
      rfl

include hu in
theorem asked (os : List Op) (o : Op) :
    read (wire s t input w (n+1) os) (edge n os.length o) = request s t input w os o := by
  simp only [read,edge,ordered,request]
  split <;> simp only [Prod.fst_swap,Prod.snd_swap,lookup s t input w hu]
  exact swap_query _ _

include hu in
theorem history (os : List Op) :
    prior s t input w os = (graph n os).map (read (wire s t input w (n+1) os)) := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    rw [prior,graph,List.map_cons,ih,← asked s t input w hu os o]
    congr 1
    · have he := edge_ok n os.length o
      rw [read,read,old _ _ _ _ _ _ _ _ he.2,old _ _ _ _ _ _ _ _ (he.1.trans_lt he.2)]
    apply List.map_congr_left
    intro p h
    have he := graph_ok n os p h
    have hp : p.1 < n+1+os.length := by omega
    rw [read,read,old _ _ _ _ _ _ _ _ hp,old _ _ _ _ _ _ _ _ (he.1.trans_lt hp)]
end Circuit.Chronology
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
