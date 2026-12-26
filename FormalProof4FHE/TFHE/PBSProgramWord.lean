module
public import FormalProof4FHE.TFHE.PBSProgramIndex
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Program
open Double Triple.Dormant Fiber
def program (N : ℕ) (g : List Op) := lower N g.reverse

def valid (N : ℕ) (g : List Op) := legal N g.reverse

instance decValid (N : ℕ) (g : List Op) : Decidable (valid N g) := decLegal _ _

theorem length_program (N : ℕ) (g : List Op) : (program N g).length = g.length := by
  rw [program,length_lower,List.length_reverse]

variable {n d : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles)

def plaintext (g : List Op) :=
  evaluate (n+1) Gate.nand.truth (Shared.Circuit.source bits) g.reverse

def ciphertext (g : List Op) (v : Batch (n+1)) :=
  evaluate (n+1) (nand (withRing (secret v.1) v.2.2.1) v.2.2.2.1 t v.2.2.2.2)
    (Circuit.inputs bits v.1 v.2.1) g.reverse

/-- Check all allocated output wires, even if a result is never reused. -/
def failure (d : ℕ) (g : List Op) (v : Batch (n+1)) :=
  ∃ j, n+1 ≤ j ∧ j < n+1+g.length ∧
    ¬ Tilt.wordOK d (secret v.1) (ciphertext bits t g v j) (plaintext bits g j)

theorem wire (d : ℕ) (g : List Op) (h : valid (n+1) g) (v : Batch (n+1))
    (j : ℕ) (hj : j < n+1+g.length) :
    Tilt.wordOK d (secret v.1) (ciphertext bits t g v j) (plaintext bits g j) ↔
    Tilt.wordOK d (secret v.1)
      (wires (secret v.1) t (Circuit.inputs bits v.1 v.2.1) (program (n+1) g)
        v.2.2 (index (n+1) g.length j))
      (logic (Shared.Circuit.source bits) (program (n+1) g) (index (n+1) g.length j)) := by
  have hi : j < n+1+g.reverse.length := by rwa [List.length_reverse]
  rw [plaintext,ciphertext,program,← correct _ _ _ _ h j hi,← correct _ _ _ _ h j hi,
      List.length_reverse,Cone.eval_logic,Cone.eval_wires]

theorem equivalent (g : List Op) (h : valid (n+1) g) (v : Batch (n+1)) :
    failure bits t d g v ↔ Tilt.failure bits t d (program (n+1) g) v := by
  constructor
  · rintro ⟨j,hj,hu,hv⟩
    refine ⟨index (n+1) g.length j,?_,fun he => hv ((wire bits t d g h v j hu).mpr he)⟩
    rw [length_program,index,ite_eq_right (not_lt.mpr hj)]
    omega
  rintro ⟨i,hi,hv⟩
  rw [length_program] at hi
  let j := n+1+g.length-1-i
  have hj : n+1 ≤ j := by unfold j; omega
  have hu : j < n+1+g.length := by unfold j; omega
  have he : index (n+1) g.length j = i := by
    rw [index,ite_eq_right (not_lt.mpr hj)]
    unfold j
    omega
  refine ⟨j,hj,hu,fun hh => hv ?_⟩
  simpa only [he] using (wire bits t d g h v j hu).mp hh
end Circuit.Program
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
