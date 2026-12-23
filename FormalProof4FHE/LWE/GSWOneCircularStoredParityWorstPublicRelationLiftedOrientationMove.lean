import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedOrientationUniformOrder

/-! # Moving control differences onto the secret argument of conditional acceptance -/

open scoped BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
open Tangent.Clique.Direct.Reorder.Block.PairOrder (pin pin_bound)
open Tangent.Clique.Direct.Reorder.Swap (path)
variable {n : ℕ}
local notation "G" => Equiv.Perm (Fin n)
open Prediction
variable {m : ℕ}
local notation "V" => Bits n
local notation "T" => Bits n → Bits n → ℝ

noncomputable def signedMean (f : T) (σ : G) : ℝ := 𝔼 s, f s (s ∘ σ)

noncomputable def vary (f : T) (i j : Fin n) (s t : V) := f (s ∘ Equiv.swap i j) t - f s t

theorem move (f : T) (i j : Fin n) : deltaAt (signedMean f) i j = signedMean (vary f i j) := by
  funext σ
  simp only [deltaAt,signedMean,vary,Finset.expect_sub_distrib]
  congr 1
  let e : Equiv.Perm (Bits n) :=
    ⟨fun s ↦ s ∘ Equiv.swap i j, fun s ↦ s ∘ Equiv.swap i j,
      by intro s; funext x; simp,by intro s; funext x; simp⟩
  refine Fintype.expect_equiv e _ _ fun s ↦ ?_
  have he : e s ∘ Equiv.swap i j = s := e.left_inv s
  rw [he]
  rfl

structure Pairs (n m : ℕ) where
  atBit : Fin m → Bool → Fin n
  unique : Function.Injective (Function.uncurry atBit)

namespace Pairs
variable (p : Pairs n m)

def Free (x : Fin n) := ∀ l b, x ≠ p.atBit l b

def Active (s : V) := ∀ l, s (p.atBit l true) ≠ s (p.atBit l false)

def Chart (s : V) (f : Bits m → Bits n) :=
  (∀ a l b, f a (p.atBit l b) = (a l ^^ b)) ∧
  (∀ a x, p.Free x → f a x = s x)

def Controls (h f : T) := ∀ s t, f s t ≠ 0 → p.Active s ∧
  ∀ u, p.Chart s u → |f s t| ≤ ∑ a, |h (u a) t|

def empty (n : ℕ) : Pairs n 0 where
  atBit l := Fin.elim0 l
  unique := by rintro ⟨l,b⟩; exact Fin.elim0 l

theorem start (h : T) : (empty n).Controls h h := by
  intro s t _
  refine ⟨fun l ↦ Fin.elim0 l,?_⟩
  intro u hu
  have he (a : Bits 0) : u a = s := funext fun x ↦ hu.2 a x (fun l ↦ Fin.elim0 l)
  simp [he]

def push (i j : Fin n) (hi : p.Free i) (hj : p.Free j) (hne : i ≠ j) :
    Pairs n (m+1) where
  atBit := Fin.cons (fun b ↦ if b then j else i) p.atBit
  unique := by
    rintro ⟨l,b⟩ ⟨r,c⟩
    cases l using Fin.cases <;> cases r using Fin.cases
    · cases b <;> cases c <;> simp [Function.uncurry,hne,Ne.symm hne]
    · cases b <;> simp [Function.uncurry,hi _ _,hj _ _]
    · cases c <;> simp [Function.uncurry,(hi _ _).symm,(hj _ _).symm]
    · intro h
      simp only [Function.uncurry,Fin.cons_succ] at h
      have e := p.unique (a₁ := (_,b)) (a₂ := (_,c)) h
      simp only [Prod.mk.injEq] at e
      simp [e.1,e.2]

end Pairs

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
