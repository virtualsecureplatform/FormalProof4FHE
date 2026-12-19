module
public import FormalProof4FHE.TFHE.PBSChronologyCompare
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

theorem start (a : ℕ) (ha : a < n+1) : Available (trace bits k t e r []) a := by
  let v := trace bits k t e r []
  let j : Fin (n+1) := ⟨a,ha⟩
  refine ⟨Space,inferInstance,inferInstance,fun _ _ => id,fun _ => Rectangle.primary,?_⟩
  intro R
  refine Chronology.compare v a (fun _ => id) R
    (fun x => Equiv.addRight (adjust j x)) (fun z => Equiv.addLeft (v.get R z a)) ?_
  intro z u _
  exact ⟨trivial,unaffected bits k t e r R z j u,0,vary bits k t e r R z j u⟩

variable (R : RingTape) (os : List Op) (p : Op)

def slide (u : Vector) (z : Masks n) : Masks n :=
  (z.1,tablePerm (secret k) t (Circuit.inputs bits k (z.1,e)) os p R r u z.2)

def perm (u : Vector) : Equiv.Perm (Masks n) := Equiv.ofBijective
  (slide bits k t e r R os p u) (Finite.injective_iff_bijective.mp (by
    rintro ⟨m,W⟩ ⟨m',W'⟩ h
    have hm : m = m' := congrArg Prod.fst h
    subst m'
    exact Prod.ext rfl ((tablePerm (secret k) t (Circuit.inputs bits k (m,e)) os p R r u).injective
      (congrArg Prod.snd h))))
end Circuit.Chronology
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
