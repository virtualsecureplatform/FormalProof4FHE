module
public import FormalProof4FHE.TFHE.PBSSeamPrimary
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Seam
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable {n : ℕ} (bits : Fin (n+1) → Bool) (k : Secret) (t : Twiddles)
  (e : Fin (n+1) → Word) (r : RowWords)

variable (p : Op) (os : List Op)

theorem inherited (a : ℕ) (h : a < n+1+os.length)
    (ha : ready (Chronology.trace bits k t e r os) a) : ready (Chronology.trace bits k t e r (p::os)) a := by
  obtain ⟨α,hα,hn,F,hf,hg⟩ := ha
  refine ⟨α,hα,hn,F,?_,hg⟩
  intro R P hp
  simp only [Chronology.get_old bits k t e r p os R _ a h,Chronology.ok_old bits k t e r p os R _ a h]
  refine hf R P ?_
  intro z z' x h₀
  apply hp
  intro j hj
  rw [Chronology.get_old _ _ _ _ _ _ _ _ _ j (hj.trans h),Chronology.get_old _ _ _ _ _ _ _ _ _ j (hj.trans h)]
  exact h₀ j hj

theorem gate (os : List Op) (p : Op) :
    ready (Chronology.trace bits k t e r (p::os)) (n+1+os.length) := by
  refine ⟨Vector,inferInstance,inferInstance,sample (secret k) t r,?_,Rectangle.boot _ _ _,Narrow.output _ _ _⟩
  intro R
  let s := secret k
  let input := fun z : Chronology.Masks n => Circuit.inputs bits k (z.1,e)
  let w := fun z : Chronology.Masks n => (R,z.2,r)
  refine expose _ _ s t r R
    (Chronology.perm bits k t e r R os p)
    (fun z => Fiber.seen s t (input z) os p (w z))
    (fun z => base s t (input z) os p (w z)) ?_
  intro z u h
  obtain ⟨he,hp⟩ := Chronology.turn_preserves s t (input z) (w z) (n+1) os p u h
  refine ⟨he,fun j hj => congrArg Smooth.suffix (Chronology.fixed s t (input z) (w z) _ os p u j hj),
    ?_⟩
  change Smooth.suffix (Chronology.wire s t (input z) (Fiber.turn s t (input z) os p (w z) u)
    (n+1) (p::os) (n+1+os.length)) = _
  rw [Chronology.newest]
  exact congrArg Smooth.suffix (shifted s t (input z) os p (w z) u hp)

theorem available (os : List Op) (a : ℕ) (ha : a < n+1+os.length) :
    ready (Chronology.trace bits k t e r os) a := by
  induction os with
  | nil => exact primary bits k t e r a ha
  | cons o os ih =>
    rw [List.length_cons] at ha
    by_cases h : a < n+1+os.length
    · exact inherited bits k t e r o os a h (ih h)
    rw [show a = n+1+os.length by omega]
    exact gate bits k t e r os o
end Circuit.Seam
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
