module
public import FormalProof4FHE.HasteBoots.HayateSwitchStages
public import FormalProof4FHE.HasteBoots.HayateSwitchRoute

@[expose] public section
/-! Instantiate the row-major layouts, query counts and challenge budgets of both recursive openings. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open NativeFields HayateDesign Plan

def bitIndex (d : ℕ) : Fin (2^d) ≃ Bits d :=
  Equiv.ofBijective bits ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨bits_inj le_rfl,by simp [Bits]⟩)

variable {E : Type} [Field E]

def rowMajor (p q : Plan E) (h : p.k = 2^q.d * q.k) : Layout p q :=
  ((finCongr h).trans finProdFinEquiv.symm).trans
    (Equiv.prodCongr (bitIndex q.d) (Equiv.refl _))

theorem rowMajor_address (p q : Plan E) (h : p.k = 2^q.d * q.k)
    (r : Fin (2^q.d)) (j : q.Input) :
    ((rowMajor p q h).symm (bits r,j)).val = r.val*q.k + j.val := by
  change ((rowMajor p q h).symm (bitIndex q.d r,j)).val = _
  simp [rowMajor,finProdFinEquiv,Nat.mul_comm,Nat.add_comm]

variable [Algebra Goldilocks E]
variable (g : Fin 6 → Goldilocks) (a : Setup)


def plan (i : Fin 6) : Plan E where
  k := (stage i).K
  n := (stage i).N
  m := (stage i).K.log2
  d := depth i
  t := (stage i).samples
  count := (stage i).draws
  A := (stage i).A
  pos := (params i).1.trans_le (params i).2.1
  C := code g a i
  e := idx i

def switching : Route (plan (E := E) g a 0) :=
  .step (rowMajor _ (plan g a 1) (by simp only [plan]; decide +kernel)) (.last _)

def rotation : Route (plan (E := E) g a 2) :=
  .step (rowMajor _ (plan g a 3) (by simp only [plan]; decide +kernel))
    (.step (rowMajor _ (plan g a 4) (by simp only [plan]; decide +kernel))
      (.step (rowMajor _ (plan g a 5) (by simp only [plan]; decide +kernel)) (.last _)))

theorem switching_cost :
    (switching (E := E) g a).cost + (plan (E := E) g a 0).d + 1 = 8 := rfl

theorem rotation_cost :
    (rotation (E := E) g a).cost + (plan (E := E) g a 2).d + 1 = 25 := rfl

variable [Fintype E]
theorem rates (i : Fin 6) (order : Fintype.card E = Profile.q)
    (b : Basis (Fin 6) Goldilocks E) (ok : Good g a) :
    (plan (E := E) g a i).Law (2^268) where
  cap := by
    rw [Fintype.card_fin]
    exact (all_samples i).2.2.1.le
  points := stage_samples g a i b order ok
  scalar := by
    unfold M
    rw [Fintype.card_fin,order]
    have size : ∀ j : Fin 6, max ((stage j).N - (stage j).A + 1) 2 * 2^268 ≤ Profile.q := by
      decide +kernel
    exact size i
  queries := (params i).2.2.2.2.2

theorem both_legal (order : Fintype.card E = Profile.q) (b : Basis (Fin 6) Goldilocks E)
    (ok : Good g a) :
    (switching (E := E) g a).Legal (2^268) ∧ (rotation (E := E) g a).Legal (2^268) := by
  have h := fun i => rates g a i order b ok
  exact ⟨⟨h 0,h 1⟩,h 2,h 3,h 4,h 5⟩


end
end FormalProof4FHE.HasteBoots.HayateSwitch
