import FormalProof4FHE.LWE.GSWOneCircular
import FormalProof4FHE.Probability.LeftoverHash

/-! # Statistical extraction of additive observations of the full body vector -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Sketch
open GSWSelfKey LeftoverHash

abbrev Mask (q n m : ℕ) := Matrix (Fin n) (Fin m) (ZMod q)
abbrev Vec (q m : ℕ) := Fin m → ZMod q
abbrev Bits (n : ℕ) := Fin n → Bool

variable {q n m : ℕ} {G : Type} [AddCommGroup G]
  (L : Vec q m →+ G) (F : Bits n → Vec q m)

def hash (A : Mask q n m) (s : Bits n) := L (vecMul (binaryEmbed s) A + F s)

def patch (i : Fin n) (b : Vec q m) : Mask q n m :=
  Matrix.of fun j ↦ if j = i then b else 0

theorem translate (A : Mask q n m) (s : Bits n) (i : Fin n) (b : Vec q m) :
    hash L F (A + patch i b) s = hash L F A s + if s i then L b else 0 := by
  have he : vecMul (binaryEmbed s) (patch i b) = if s i then b else 0 := by
    funext j
    cases h : s i <;> simp [patch, vecMul, dotProduct, ite_apply, mul_ite, binaryEmbed, h]
  rw [hash, vecMul_add, he, add_right_comm, map_add, hash]
  split <;> simp

variable [NeZero q] [Fintype G] [DecidableEq G]

theorem universal (hL : Function.Surjective L) :
    IsTwoUniversal (Mask q n m) (Bits n) G (hash L F) := by
  intro x y hxy
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
  choose lift hl using hL
  let C := {A : Mask q n m // hash L F A x = hash L F A y}
  let f : C × G → Mask q n m := fun p ↦ p.1.val + patch i (lift p.2)
  have hd (p : C × G) : hash L F (f p) x - hash L F (f p) y =
      if x i then p.2 else -p.2 := by
    simp only [f, translate, hl, p.1.property]
    cases a : x i <;> cases b : y i <;> simp [a,b] at hi ⊢
  have hf : Function.Injective f := by
    intro p r he
    have h := hd p
    rw [he, hd] at h
    have hb : p.2 = r.2 := by split at h <;> simp_all
    refine Prod.ext (Subtype.ext ?_) hb
    unfold f at he
    rw [hb] at he
    exact add_right_cancel he
  rw [← Fintype.card_subtype, ← Fintype.card_prod]
  exact Fintype.card_le_of_injective f hf

variable [SampleableType G]

theorem distance (hL : Function.Surjective L) :
    tvDist (hashed (hash L F)) (LeftoverHash.ideal (Seed := Mask q n m) (Output := G)) ≤
      Real.sqrt (Fintype.card G / (2:ℝ)^n) / 2 := by
  simpa [Bits] using leftover_hash_lemma (hash L F) (universal L F hL)

end FormalProof4FHE.LWE.GSWOneCircular.Sketch
