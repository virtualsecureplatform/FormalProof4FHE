module
public import FormalProof4FHE.TFHE.PBSNarrowPeel
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Narrow
open Double Triple.Dormant Fiber Smooth
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable {n : ℕ} (bits : Fin (n+1) → Bool) (k : Secret) (t : Twiddles)
  (e : Fin (n+1) → Word) (r : RowWords)

theorem start (a : ℕ) (ha : a < n+1) : sourceAt (Chronology.trace bits k t e r []) a := by
  let v := Chronology.trace bits k t e r []
  let j : Fin (n+1) := ⟨a,ha⟩
  refine ⟨Space,inferInstance,inferInstance,fun _ _ => id,⟨fun _ => Rectangle.primary,?_⟩,fun _ => Narrow.input⟩
  intro R
  refine Chronology.compare v a (fun _ => id) R
    (fun x => Equiv.addRight (Chronology.adjust j x)) (fun z => Equiv.addLeft (v.get R z a)) ?_
  intro z u _
  exact ⟨trivial,Chronology.unaffected bits k t e r R z j u,0,Chronology.vary bits k t e r R z j u⟩

variable (p : Op) (os : List Op)

theorem inherited (a : ℕ) (h : a < n+1+os.length)
    (ha : sourceAt (Chronology.trace bits k t e r os) a) : sourceAt (Chronology.trace bits k t e r (p::os)) a := by
  obtain ⟨α,hα,hn,F,hf,hg⟩ := ha
  refine ⟨α,hα,hn,F,⟨hf.1,?_⟩,hg⟩
  intro R P hp
  simp only [Chronology.get_old bits k t e r p os R _ a h,Chronology.ok_old bits k t e r p os R _ a h]
  refine hf.2 R P ?_
  intro z z' x h₀
  apply hp
  intro j hj
  rw [Chronology.get_old _ _ _ _ _ _ _ _ _ j (hj.trans h),Chronology.get_old _ _ _ _ _ _ _ _ _ j (hj.trans h)]
  exact h₀ j hj

theorem step (os : List Op) (p : Op) :
    sourceAt (Chronology.trace bits k t e r (p::os)) (n+1+os.length) := by
  refine ⟨Vector,inferInstance,inferInstance,sample (secret k) t r,⟨Rectangle.boot _ _ _,?_⟩,Narrow.output _ _ _⟩
  intro R
  let s := secret k
  let input := fun z : Chronology.Masks n => Circuit.inputs bits k (z.1,e)
  let w := fun z : Chronology.Masks n => (R,z.2,r)
  refine Chronology.compare _ _ (fun i => sample (secret k) t r i R) _
    (Chronology.perm bits k t e r R os p)
    (fun z => Equiv.addLeft (Fiber.seen s t (input z) os p (w z))) ?_
  intro z u h
  obtain ⟨he,hp⟩ := Chronology.turn_preserves s t (input z) (w z) (n+1) os p u h
  exact ⟨he,fun j hj => congrArg Smooth.suffix (Chronology.fixed s t (input z) (w z) _ os p u j hj),
    Chronology.last s t (input z) (w z) _ os p u hp⟩

theorem available (os : List Op) (a : ℕ) (ha : a < n+1+os.length) :
    sourceAt (Chronology.trace bits k t e r os) a := by
  induction os with
  | nil => exact start bits k t e r a ha
  | cons o os ih =>
    rw [List.length_cons] at ha
    by_cases h : a < n+1+os.length
    · exact inherited bits k t e r o os a h (ih h)
    rw [show a = n+1+os.length by omega]
    exact step bits k t e r os o
end Circuit.Narrow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
