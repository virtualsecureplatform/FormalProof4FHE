import FormalProof4FHE.LWE.GSWOneCircularTangentPrefix

/-! # Propagating a mismatch clique through the stored-key compiler -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Fresh
open Recycle Restriction GSWSelfKey GSWSampling Prediction Reduction Interaction

variable {q n d l : ℕ} [NeZero q] (e : Fin d ⊕ Fin l ≃ Fin n)
  (a : ℕ) (g : GSWGadget.Parameters q) (p : ℕ)
local notation "N" => d.choose 2
local notation "M" => errorCount g n p
local notation "C" => Core.compiler e a g p
local notation "Raw" => BatchTranscript (ZMod q) d (d.choose 2)

variable (u : Vec q (d.choose 2)) (X : BatchTranscript (ZMod q) d (d.choose 2))

def bump := (Core.compiler e a g p (0,u)).2

omit [NeZero q] in
theorem builder (i j : Fin n) :
    Core.builder e (X.1, X.2 + u) 0 i j =
      ((Core.builder e X 0 i j).1, (Core.builder e X 0 i j).2 +
        (Core.builder e (0,u) 0 i j).2) := by
  unfold Core.builder
  cases e.symm i <;> cases e.symm j <;> simp [Core.raiseTerm, Triangle.read]
  all_goals first | rfl | split <;> simp

theorem term (c : Fin (errorCount g n p)) :
    Core.term e (X.1, X.2 + u) a g p c =
      ((Core.term e X a g p c).1, (Core.term e X a g p c).2 +
        (Core.term e (0,u) a g p c).2) := by
  unfold Core.term Product.term
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) c
  · simp; rfl
  simp only [Fin.addCases_right, Product.control]
  split
  · simp; rfl
  split
  · simp; rfl
  rw [builder]
  unfold Product.amplify
  split <;> simp [mul_add]; rfl

theorem compiler : C (X.1, X.2 + u) = ((C X).1, (C X).2 + bump e a g p u) := by
  apply Prod.ext
  · ext i j
    simp only [Core.compiler, term]
  · funext j
    simp only [Core.compiler, term, Pi.add_apply, bump]

theorem public_zero (j : Fin p) :
    bump e a g p u (Fin.castAdd (n * ((n+1)*g.levels)) j) = 0 := by
  simp [bump, Core.compiler, Core.term, Product.term]

theorem outer_small (s : Bits d) (S : Groups d) (c : Triangle.Index d) :
    (LatticeCrypto.centeredRepr (outer a (offset (q := q) s S) c)).natAbs ≤ 2^a := by
  have hp : (LatticeCrypto.centeredRepr ((2:ZMod q)^a)).natAbs ≤ 2^a := by
    simpa using TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le (q := q) (2^a)
  have hz : (LatticeCrypto.centeredRepr (0 : ZMod q)).natAbs ≤ 2^a :=
    (by simpa using TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le (q := q) 0 :
      (LatticeCrypto.centeredRepr (0 : ZMod q)).natAbs ≤ 0).trans (Nat.zero_le _)
  rw [edge]
  unfold sign
  split_ifs <;> simp [LatticeCrypto.centeredRepr_natAbs_neg, hp, hz]

def target (S : Groups d) : Target q d M := fun s ↦
  internal e g p s + bump e a g p (outer a (offset s S))

theorem shifted_good (s : Bits d) (S : Groups d) (f : Vec q (d.choose 2))
    (A : Table (Vec q d) (d.choose 2)) (T : ℕ) (hb : g.base = 2)
    (hs : ∀ j : Fin g.levels, 2 ^ (j.val - a) * T ≤ 2 ^ a)
    (hf : ∀ i, (LatticeCrypto.centeredRepr (f i)).natAbs ≤ T) :
    ¬bad C (target e a g p S) (2^a) (s, encode (binaryEmbed s) A
      (f + Triangle.signal a s + outer a (offset s S)), 0) := by
  let Y := encode (binaryEmbed s) A (f + Triangle.signal a s)
  let z := outer a (offset (q := q) s S)
  have he : encode (binaryEmbed s) A (f + Triangle.signal a s + z) = (Y.1, Y.2 + z) := by
    simp [Y, encode, batch, add_assoc]
  have hr : Reduction.residual C (target e a g p S) (s,(Y.1,Y.2 + z),0) =
      Reduction.residual C (internal e g p) (s,Y,0) := by
    simp only [Reduction.residual, compiler, target, z]
    abel
  rw [he]
  unfold bad
  rw [hr]
  exact Core.compile_bound e s a g p f A T hb hs hf

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Fresh
