import FormalProof4FHE.LWE.GSWOneCircularShuffleVertices

/-! # Exact simulation of a triangular table with a shared outer-product shift -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent
open GSWSelfKey Recycle Restriction Prediction

variable {q d m : ℕ} [NeZero q] (a : ℕ)
local notation "N" => d.choose 2
local notation "Raw" => BatchTranscript (ZMod q) d (d.choose 2)

def outer (z : Vec q d) : Vec q N := fun c ↦
  2^a * z (Half.pair c).1 * z (Half.pair c).2

def slope (z : Vec q d) : Masks q d N := fun i c ↦
  (if i = (Half.pair c).1 then -(2^a * z (Half.pair c).2) else 0) +
  (if i = (Half.pair c).2 then -(2^a * z (Half.pair c).1) else 0)

omit [NeZero q] in
theorem phase (s : Bits d) (g : Vec q d) :
    vecMul (binaryEmbed s) (slope a g) + Triangle.signal a s +
      outer a (g + binaryEmbed s) = outer a g := by
  funext c
  obtain ⟨i,j,h,rfl⟩ := Triangle.covers c
  simp [slope, outer, vecMul, dotProduct, Half.pair_rank, Triangle.signal_rank,
    mul_add, mul_ite, Finset.sum_add_distrib]
  ring

variable (e : Fin m ⊕ Fin (d-m) ≃ Fin d) (χ : ProbComp (ZMod q))
  (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool) (v : Vec q (d-m))

def pack (w : Vec q m) := join e (ZMod q) (w,v)

def guess (s : Bits d) (w : Vec q m) :=
  pack e v w - known e (PartialSearch.known e s)

omit [NeZero q] in
theorem shifted (s : Bits d) (w : Vec q m) :
    guess e v s w + binaryEmbed s =
      pack e v (w + binaryEmbed (((join e Bool).symm s).1)) := by
  obtain ⟨⟨x,y⟩,rfl⟩ := (join e Bool).surjective s
  rw [guess, PartialSearch.known, Equiv.symm_apply_apply, Restriction.split]
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j <;> simp [pack, join, Restriction.hidden, known]

def change (s : Bits d) (X : Raw) : ProbComp Bool := do
  let w ← $ᵗ Vec q m
  let g := guess e v s w
  K (X.1 + slope a g, X.2 + outer a g)

def test := Prefix.padWith e (change a e K v)

def shift (z : Vec q d) (X : Raw) := K (X.1, X.2 + outer a z)

def randomized (X : Raw) : ProbComp Bool := do
  let w ← $ᵗ Vec q m
  shift a K (pack e v w) X

theorem law :
    evalDist (LearningWithErrors.realExperiment (binary m N χ) (test a e K v)) =
      evalDist (Triangle.source a χ d >>= randomized a e K v) := by
  have hk (x : Bits m) (y : Bits (d-m)) :
      change a e K v (join e Bool (x,y)) =
        change a e K v (join e Bool (fun _ ↦ false,y)) := by
    funext X
    simp only [change, guess, PartialSearch.known, Equiv.symm_apply_apply]
  rw [test, Prefix.realWith e χ _ hk]
  simp only [Pair.instanceDraw, Triangle.source, bind_assoc, pure_bind, change, randomized]
  refine evalDist_bind_congr' _ fun s ↦ ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun f ↦ ?_
  rw [evalDist_bind_bind_swap]
  let Z := Equiv.addRight (binaryEmbed (((join e Bool).symm s).1) : Vec q m)
  conv_rhs =>
    rw [evalDist_bind_bind_swap, ← evalDist_bind_bijective_uniform_cross Z Z.bijective]
  refine evalDist_bind_congr' _ fun w ↦ ?_
  let g := guess e v s w
  let E := (Equiv.addRight (slope a g)).trans rows.symm
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  have ha : rows (E A) = A + slope a g := rows.apply_symm_apply _
  have hz : pack e v (Z w) = g + binaryEmbed s := (shifted e v s w).symm
  simp only [shift, encode, batch, ha, hz, vecMul_add]
  rw [← phase a s (guess e v s w)]
  unfold g
  congr 2
  abel

theorem uniform :
    evalDist (LearningWithErrors.randomExperiment (binary m N χ) (test a e K v)) =
      evalDist (($ᵗ Raw) >>= K) := by
  rw [test, Prefix.uniformWith]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Bits (d-m)) (by simp)]
  refine evalDist_bind_congr' _ fun y ↦ ?_
  unfold change
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Vec q m) (by simp)]
  refine evalDist_bind_congr' _ fun w ↦ ?_
  let g := guess e v (join e Bool (fun _ ↦ false,y)) w
  let E := Equiv.addRight ((slope a g, outer a g) : Raw)
  exact evalDist_bind_bijective_uniform_cross E E.bijective K

end FormalProof4FHE.LWE.GSWOneCircular.Tangent
