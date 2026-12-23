module
public import FormalProof4FHE.TFHE.PBSChronologyTurn
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Chronology
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable {n : ℕ} (bits : Fin (n+1) → Bool) (k : Secret) (t : Twiddles)
  (e : Fin (n+1) → Word) (r : RowWords)

theorem step (os : List Op) (p : Op) :
    Available (trace bits k t e r (p::os)) (n+1+os.length) := by
  refine ⟨Vector,inferInstance,inferInstance,sample (secret k) t r,boot _ _ _,?_⟩
  intro R
  let s := secret k
  let input := fun z : Masks n => Circuit.inputs bits k (z.1,e)
  let w := fun z : Masks n => (R,z.2,r)
  refine Chronology.compare _ _ (fun i => sample (secret k) t r i R) _
    (perm bits k t e r R os p)
    (fun z => Equiv.addLeft (seen s t (input z) os p (w z))) ?_
  intro z u h
  obtain ⟨he,hp⟩ := turn_preserves s t (input z) (w z) (n+1) os p u h
  exact ⟨he,fun j hj => congrArg Smooth.suffix (fixed s t (input z) (w z) _ os p u j hj),
    last s t (input z) (w z) _ os p u hp⟩

theorem available (os : List Op) (a : ℕ) (ha : a < n+1+os.length) :
    Available (trace bits k t e r os) a := by
  induction os with
  | nil => exact start bits k t e r a ha
  | cons o os ih =>
    rw [List.length_cons] at ha
    by_cases h : a < n+1+os.length
    · exact inherited bits k t e r o os a h (ih h)
    rw [show a = n+1+os.length by omega]
    exact step bits k t e r os o
end Circuit.Chronology
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
