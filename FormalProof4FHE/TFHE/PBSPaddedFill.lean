module
public import FormalProof4FHE.TFHE.PBSForwardBounds
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Padded
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable {m : ℕ} {ρ : Type}
variable {α : Fin m → Type}
variable (v : Exposure.Trace ρ) (F : (j : Fin m) → Exposure.Cell → RingTape → α j → Space)
variable (j : Fin m) (R : RingTape)

abbrev Extra {m : ℕ} (α : Fin m → Type) := (j : Fin m) → α j

open Classical in
/-- Complete an observed prefix for a finite counting argument. Until
the guard is lost all vertex values agree with the given trace. Later
entries are comparison coordinates, one from each existing bound. -/
def fill : Exposure.Trace (Extra α × ρ) where
  get S w a := if h : a < m then
    if v.ok S w.2 a then v.get S w.2 a else F ⟨a,h⟩ 0 S (w.1 ⟨a,h⟩)
    else 0
  ok _ _ _ := True
  earlier _ _ _ _ _ _ := trivial

theorem real (x : Extra α) (z : ρ) (h : v.ok R z j) :
    (fill v F).get R (x,z) j = v.get R z j := by
  simp [fill,j.isLt,h]

theorem backup (x : Extra α) (z : ρ) (h : ¬v.ok R z j) :
    (fill v F).get R (x,z) j = F j 0 R (x j) := by
  simp [fill,j.isLt,h]

theorem past (x : Extra α) (z z' : ρ) (hz : v.ok R z j) (hz' : v.ok R z' j)
    (h : ∀ a < j.val, v.get R z a = v.get R z' a) :
    ∀ a < j.val, (fill v F).get R (x,z) a = (fill v F).get R (x,z') a := by
  intro a ha
  have hn := ha.trans j.isLt
  exact (real v F ⟨a,hn⟩ R x z (v.earlier _ _ _ _ ha hz)).trans
    ((h a ha).trans (real v F ⟨a,hn⟩ R x z' (v.earlier _ _ _ _ ha hz')).symm)

theorem earlier (x : Extra α) (z : ρ) (u : α j) :
    ∀ a < j.val, (fill v F).get R (x,z) a =
      (fill v F).get R (Function.update x j u,z) a := by
  intro a ha
  have hn := ha.trans j.isLt
  have hne : (⟨a,hn⟩ : Fin m) ≠ j := fun he => ha.ne (congrArg Fin.val he)
  simp [fill,hn,hne]

def swap (w : Extra α × α j) := (Function.update w.1 j w.2,w.1 j)

theorem inverse : Function.Involutive (swap (α := α) j) := by
  intro w
  simp [swap]

def flip : Equiv.Perm (Extra α × α j) where
  toFun := swap j
  invFun := swap j
  left_inv := inverse j
  right_inv := inverse j

variable [∀ j, Fintype (α j)] [∀ j, Nonempty (α j)]

theorem vary (p : Extra α → α j → ℝ)
    (h : ∀ x u w, p x u = p (Function.update x j w) u) :
    (𝔼 x, p x (x j)) = 𝔼 x, 𝔼 u, p x u := by
  have he := Fintype.expect_equiv (flip (α := α) j) (fun w => p w.1 (w.1 j))
    (fun w => p w.1 w.2) (fun w => h w.1 (w.1 j) w.2)
  simpa only [← Finset.univ_product_univ,Finset.expect_product,Fintype.expect_const] using he
end Circuit.Padded
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
