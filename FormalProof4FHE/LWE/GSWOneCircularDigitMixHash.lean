import FormalProof4FHE.LWE.GSWOneCircularNativeTriangleCircuit

/-! # A seeded hash with one offset and multi-bit coefficients -/

open scoped BigOperators Classical

namespace FormalProof4FHE.LWE.GSWOneCircular.DigitMix

open OracleComp
open scoped FormalProof4FHE ENNReal
open LeftoverHash (IsTwoUniversal)
open Recycle (Table rows batch encode pack)
open HelperEntropy (high)

/-! ## Hashing with multi-bit coefficients and a common offset -/

section

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {r m t : ℕ}
local notation "Seed" => Table G (r+1)
local notation "Input" => Fin r → Fin t

/-- The first column has coefficient one. The remaining coefficients
are independent integers in [0,t). -/
def mix (A : Seed) (x : Input) := A 0 + ∑ i, (x i).val • A i.succ

def hash (f : G → H) (A : Seed) (x : Input) := f (mix A x)

def Shifts (t : ℕ) (f : G → H) :=
  ∀ a b : Fin t, a ≠ b → ∀ z : H, ∃ u : G, ∀ v : G,
    f (v + (a.val • u - b.val • u)) = f v + z

theorem mix_add (A B : Seed) (x : Input) :
    mix (A+B) x = mix A x + mix B x := by
  simp only [mix,Pi.add_apply,smul_add,Finset.sum_add_distrib]
  abel

def adjustment (i : Fin r) (b : Fin t) (u : G) : Seed :=
  Fin.cons (-(b.val • u)) fun j ↦ if j = i then u else 0

theorem adjust (i : Fin r) (b : Fin t) (u : G) (x : Input) :
    mix (adjustment i b u) x = (x i).val • u - b.val • u := by
  simp only [mix,adjustment,Fin.cons_zero,Fin.cons_succ,smul_ite,smul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  abel

variable [Fintype G] [Fintype H] [DecidableEq H]

theorem universal {f : G → H} (hf : Shifts t f) :
    IsTwoUniversal (Table G (r+1)) (Fin r → Fin t) H (hash f) := by
  intro x y hxy
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
  choose U hU using hf _ _ hi
  let C := {A : Seed // hash f A x = hash f A y}
  let inject := fun p : C × H ↦ p.1.val + adjustment i (y i) (U p.2)
  have he (p : C × H) : hash f (inject p) x - hash f (inject p) y = p.2 := by
    have ha := p.1.property
    unfold hash at ha ⊢
    simp only [inject,mix_add,adjust,hU,sub_self,add_zero,ha,add_sub_cancel_left]
  have hn : Function.Injective inject := by
    rintro ⟨⟨A,ha⟩,z⟩ ⟨⟨B,hb⟩,w⟩ hab
    have h : z = w := (he (⟨A,ha⟩,z)).symm.trans
      ((congrArg (fun Y ↦ hash f Y x - hash f Y y) hab).trans (he (⟨B,hb⟩,w)))
    subst w
    have h' : A = B := add_right_cancel hab
    subst B
    rfl
  rw [← Fintype.card_subtype,← Fintype.card_prod]
  exact Fintype.card_le_of_injective inject hn

end

/-! ## Extracting arbitrarily many columns from one public table -/

section

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {r m t : ℕ}
local notation "Seed" => Table G (r+1)

variable [Fintype G] [Fintype H] [DecidableEq H] [NeZero t]
variable [SampleableType G] [SampleableType H]

abbrev Tape (t r m : ℕ) := Fin m → Fin r → Fin t

def many (f : G → H) (A : Seed) (c : Tape t r m) : Table H m := fun i ↦ hash f A (c i)

noncomputable def cost (t r m : ℕ) (N : ℝ) := m * (Real.sqrt (N / (t:ℝ)^r) / 2)

theorem extract {f : G → H} (hf : Shifts t f)
    {B : Type} (K : Seed → Table H m → ProbComp B) :
    tvDist (do
        let A ← $ᵗ Seed
        let c ← $ᵗ Tape t r m
        K A (many f A c))
      (do
        let A ← $ᵗ Seed
        let Y ← $ᵗ Table H m
        K A Y) ≤ cost t r m (Fintype.card H) := by
  have h := SeededProductTV.leftover_hash_columns_postprocess
    (hash (r := r) f (t := t)) (universal hf) m (fun x ↦ K x.1 x.2)
  unfold tvDist at h ⊢
  rw [evalDist_bind,SeededProductTV.evalDist_hashedColumns_eq_uniform_tape,← evalDist_bind,
    evalDist_bind (SeededProductTV.idealColumns _),
    SeededProductTV.evalDist_idealColumns_eq_uniform_tape,← evalDist_bind] at h
  simpa only [SeededProductTV.joint,bind_assoc,pure_bind,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_pow,cost,many,Tape,Table] using! h

theorem mixed {f : G → H} (hf : Shifts t f) (K : Seed → Table H m → ProbComp Bool) :
    |(𝔼 A, 𝔼 c : Tape t r m, Pr[= true | K A (many f A c)].toReal) -
      𝔼 A, 𝔼 Y, Pr[= true | K A Y].toReal| ≤ cost t r m (Fintype.card H) := by
  have he := (abs_probOutput_toReal_sub_le_tvDist _ _).trans (extract hf K)
  simpa only [PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card] using he

end

end FormalProof4FHE.LWE.GSWOneCircular.DigitMix
