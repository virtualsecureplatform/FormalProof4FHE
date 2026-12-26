module
public import FormalProof4FHE.TFHE.PBSExposureUnion
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Chronology
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable (s : Setup stock) (t : Twiddles) (input : ℕ → Cipher) (w : Sample) (N : ℕ)

/-- Keep only the part of the guard through the requested vertex.
For a primary input this is always true. -/
def guard : List Op → ℕ → Prop
  | [],_ => True
  | o::os,a => if a < N+os.length then guard os a else
      History.independent (prior s t input w (o::os))

theorem full (os : List Op) (h : History.independent (prior s t input w os)) (a : ℕ) :
    guard s t input w N os a := by
  induction os with
  | nil => trivial
  | cons p ps ih =>
    rw [guard]
    split
    · apply ih
      rw [prior,History.independent] at h
      exact h.2
    exact h

theorem lower (os : List Op) (a b : ℕ) (hab : b < a) (h : guard s t input w N os a) :
    guard s t input w N os b := by
  induction os with
  | nil => trivial
  | cons o os ih =>
    rw [guard] at h
    split at h
    next ha =>
      rw [guard,ite_eq_left (hab.trans ha)]
      exact ih h
    exact full s t input w N _ h b

def wire (os : List Op) (a : ℕ) := wires s t input os w (Program.index N os.length a)

theorem old (p : Op) (os : List Op) (a : ℕ) (h : a < N+os.length) :
    wire s t input w N (p::os) a = wire s t input w N os a := by
  rw [wire,List.length_cons,Program.next _ _ _ h]
  rfl

theorem newest (p : Op) (os : List Op) :
    wire s t input w N (p::os) (N+os.length) = wires s t input (p::os) w 0 := by
  rw [wire,List.length_cons,Program.last]
end Circuit.Chronology
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
