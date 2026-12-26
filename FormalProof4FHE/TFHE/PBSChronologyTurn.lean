module
public import FormalProof4FHE.TFHE.PBSChronologyStart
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
  (os : List Op) (p : Op) (u : Vector)

theorem turn_preserves
    (h : guard s t input (turn s t input os p w u) N (p::os) (N+os.length)) :
    guard s t input w N (p::os) (N+os.length) ∧ pivot s t input w os p := by
  have hh := (direction_exists (plan s t input w os p)).choose_spec.1
  rw [guard,ite_eq_right (lt_irrefl _),Fiber.turn,prior_cons_fixed s t input w os p (direction (plan s t input w os p)) u hh] at h
  rw [guard,ite_eq_right (lt_irrefl _)]
  refine ⟨h,?_⟩
  rw [prior,History.independent] at h
  exact h.1

theorem fixed (j : ℕ) (hj : j < N+os.length) :
    wire s t input (turn s t input os p w u) N (p::os) j = wire s t input w N (p::os) j := by
  rw [old _ _ _ _ N _ _ j hj,old _ _ _ w N _ _ j hj]
  exact wires_fixed _ _ _ _ _ _ _ (direction_exists (plan s t input w os p)).choose_spec.1 _

theorem last (hp : pivot s t input w os p) :
    ∃ i, Smooth.suffix (wire s t input (turn s t input os p w u) N (p::os) (N+os.length)) =
      sample s t w.2.2 i w.1 (seen s t input os p w + u) := by
  obtain ⟨i,hi⟩ := Fiber.projected s t input os p (turn s t input os p w u)
  rw [seen_move s t input os p w u hp] at hi
  rw [Chronology.newest]
  exact ⟨i,congrArg Smooth.suffix hi⟩
end Circuit.Chronology
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
