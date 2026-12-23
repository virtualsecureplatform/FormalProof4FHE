module
public import FormalProof4FHE.TFHE.PBSChronologyGuard
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Chronology
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
abbrev Masks (n : ℕ) := MasksIn (n+1) × SwitchMasks
variable {n : ℕ} (bits : Fin (n+1) → Bool) (k : Secret) (t : Twiddles)
  (e : Fin (n+1) → Word) (r : RowWords)

def trace (os : List Op) : Exposure.Trace (Masks n) where
  get R z j := Smooth.suffix (wire (secret k) t (Circuit.inputs bits k (z.1,e)) (R,z.2,r) (n+1) os j)
  ok R z := guard (secret k) t (Circuit.inputs bits k (z.1,e)) (R,z.2,r) (n+1) os
  earlier _ _ := lower _ _ _ _ _ os

variable (p : Op) (os : List Op)

theorem get_old (R : RingTape) (z : Masks n) (a : ℕ) (h : a < n+1+os.length) :
    (trace bits k t e r (p::os)).get R z a = (trace bits k t e r os).get R z a :=
  congrArg Smooth.suffix (old _ _ _ _ _ p os a h)

theorem ok_old (R : RingTape) (z : Masks n) (a : ℕ) (h : a < n+1+os.length) :
    (trace bits k t e r (p::os)).ok R z a = (trace bits k t e r os).ok R z a := by
  simp only [trace,guard,h,↓reduceIte]

theorem inherited (a : ℕ) (h : a < n+1+os.length)
    (ha : Available (trace bits k t e r os) a) : Available (trace bits k t e r (p::os)) a := by
  obtain ⟨α,hα,hn,F,hf⟩ := ha
  refine ⟨α,hα,hn,F,hf.1,?_⟩
  intro R P hp
  simp only [get_old bits k t e r p os R _ a h,ok_old bits k t e r p os R _ a h]
  refine hf.2 R P ?_
  intro z z' x h₀
  apply hp
  intro j hj
  rw [get_old _ _ _ _ _ _ _ _ _ j (hj.trans h),get_old _ _ _ _ _ _ _ _ _ j (hj.trans h)]
  exact h₀ j hj
end Circuit.Chronology
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
