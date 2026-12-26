module
public import FormalProof4FHE.TFHE.PBSRelabelTrace
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Relabel
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable {n : ℕ} (σ : Equiv.Perm (Fin (n+1)))
variable (s : Finset Op)

variable (bits : Fin (n+1) → Bool) (k : Secret) (t : Twiddles)
  (e : Fin (n+1) → Word) (r : RowWords)
variable (os : List Op)
local notation "V" => Chronology.trace bits k t e r
local notation "D" => trace σ (V os)

theorem base (R : RingTape) (z : Chronology.Masks n) (j : ℕ) (hj : j < n+1) :
    (V os).get R z j = (V []).get R z j ∧ (V os).ok R z j := by
  induction os with
  | nil => exact ⟨rfl,trivial⟩
  | cons p ps ih =>
    have hh := hj.trans_le (Nat.le_add_right _ ps.length)
    rw [Chronology.get_old _ _ _ _ _ _ _ _ _ _ hh,Chronology.ok_old _ _ _ _ _ _ _ _ _ _ hh]
    exact ih

theorem vary (R : RingTape) (z : Chronology.Masks n) (j : ℕ) (hj : j < n+1) (x : Space) :
    let a : Fin (n+1) := ⟨index σ.symm j,primary _ hj⟩
    (D).get R (z+Chronology.adjust a x) j = (D).get R z j + x := by
  let a : Fin (n+1) := ⟨index σ.symm j,primary _ hj⟩
  change (V os).get R (z+Chronology.adjust a x) a.val = (V os).get R z a.val + x
  rw [(base bits k t e r os R _ _ a.isLt).1,(base bits k t e r os R z _ a.isLt).1]
  exact Chronology.vary _ _ _ _ _ _ _ _ _

theorem fixed_other (R : RingTape) (z : Chronology.Masks n) (j : ℕ)
    (hj : j < n+1) (x : Space) (i : ℕ) (hi : i < j) :
    let a : Fin (n+1) := ⟨index σ.symm j,primary _ hj⟩
    (D).get R (z+Chronology.adjust a x) i = (D).get R z i := by
  let a : Fin (n+1) := ⟨index σ.symm j,primary _ hj⟩
  let b : Fin (n+1) := ⟨index σ.symm i,primary _ (hi.trans hj)⟩
  have hn : b ≠ a := fun he => hi.ne (injective σ.symm (congrArg Fin.val he))
  change (V os).get R (z+Chronology.adjust a x) b.val = (V os).get R z b.val
  rw [(base bits k t e r os R _ _ b.isLt).1,(base bits k t e r os R z _ b.isLt).1]
  funext l
  rw [Chronology.primary_mask _ _ _ _ _ _ _ _ b.isLt,Chronology.primary_mask _ _ _ _ _ _ _ _ b.isLt]
  simp [Chronology.adjust,hn]

theorem available (j : ℕ) (hj : j < n+1+os.length) :
    Leaf.supplied D j := by
  by_cases h : j < n+1
  · let a : Fin (n+1) := ⟨index σ.symm j,primary _ h⟩
    refine ⟨Space,inferInstance,inferInstance,fun _ _ => id,⟨fun _ => Rectangle.primary,?_⟩,
      fun _ => Leaf.primary⟩
    intro R
    refine Chronology.compare D j (fun _ => id) R
      (fun x => Equiv.addRight (Chronology.adjust a x)) (fun z => Equiv.addLeft ((D).get R z j)) ?_
    intro z u _
    exact ⟨(base bits k t e r os R _ j h).2,fixed_other σ bits k t e r os R z j h u,0,
      vary σ bits k t e r os R z j h u⟩
  exact supplied σ _ (not_lt.mp h) (Leaf.available bits k t e r os j hj)
end Circuit.Relabel
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
