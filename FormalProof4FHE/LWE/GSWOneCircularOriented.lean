import FormalProof4FHE.LWE.GSWOneCircularColorSweep

/-! # Sharing a guess across all rows assigned to one secret coordinate -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Oriented
open GSWSelfKey Recycle Restriction Prediction Half Interaction

abbrev Plan (d : ℕ) := Triangle.Index d → Bool

variable {q d : ℕ} [NeZero q] (o : Plan d) (a : ℕ)
local notation "N" => d.choose 2
local notation "Raw" => BatchTranscript (ZMod q) d (d.choose 2)

def owner (c : Triangle.Index d) := if o c then (pair c).1 else (pair c).2
def other (c : Triangle.Index d) := if o c then (pair c).2 else (pair c).1

def change (g : Bits d) (r : Vec q N) : Masks q d N := fun i c ↦
  (if i = other o c then 2^a * High.bit (g (owner o c)) else 0) -
  (if i = owner o c then 2^a * r c else 0)

variable (s : Bits d)

def misses : Equiv.Perm (Bits d) where
  toFun g i := xor (s i) (g i)
  invFun w i := xor (s i) (w i)
  left_inv g := by funext i; simp
  right_inv w := by funext i; simp

def residues : Equiv.Perm (Vec q N) where
  toFun r c := if s (owner o c) then r c + binaryEmbed s (other o c)
    else -(r c + binaryEmbed s (other o c))
  invFun z c := (if s (owner o c) then z c else -z c) - binaryEmbed s (other o c)
  left_inv r := by funext c; cases h : s (owner o c) <;> simp [h]
  right_inv z := by funext c; cases h : s (owner o c) <;> simp [h]

omit [NeZero q] in
theorem oriented_signal (c : Triangle.Index d) :
    Triangle.signal (q := q) a s c =
      -(2 ^ a * binaryEmbed s (other o c) * binaryEmbed s (owner o c)) := by
  obtain ⟨i,j,h,rfl⟩ := Triangle.covers c
  rw [Triangle.signal_rank]
  cases ho : o (Triangle.rank i j h) <;> simp [owner, other, pair_rank, ho]
  ring

omit [NeZero q] in
theorem phase (g : Bits d) (r : Vec q N) :
    vecMul (binaryEmbed s) (change o a g r) + Triangle.signal a s +
      noise a (misses s g ∘ owner o) (residues o s r) =
        correction a (g ∘ owner o) r := by
  funext c
  simp only [vecMul, dotProduct, Pi.add_apply, change, mul_sub, Finset.sum_sub_distrib,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    oriented_signal o, noise, misses, residues, Equiv.coe_fn_mk, correction, Function.comp_apply]
  cases hi : s (other o c) <;> cases hj : s (owner o c) <;> cases g (owner o c) <;>
    simp [binaryEmbed, High.bit, hi, hj] <;> ring

variable (χ : ProbComp (ZMod q)) (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool)

def test (X : Raw) : ProbComp Bool := do
  let g ← $ᵗ Bits d
  let r ← $ᵗ Vec q N
  K (X.1 + change o a g r, X.2 + correction a (g ∘ owner o) r)

def blur (X : Raw) : ProbComp Bool := do
  let w ← $ᵗ Bits d
  fixed a K (w ∘ owner o) X

theorem real_law :
    evalDist (LearningWithErrors.realExperiment (binary d N χ) (test o a K)) =
      evalDist (Triangle.source a χ d >>= blur o a K) := by
  simp only [LearningWithErrors.realExperiment, LearningWithErrors.distr, binary,
    embeddedBatchProblem, Triangle.source, bind_assoc, pure_bind, test, blur, fixed]
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun s ↦ ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun f ↦ ?_
  rw [evalDist_bind_bind_swap]
  conv_rhs =>
    rw [evalDist_bind_bind_swap, ← evalDist_bind_bijective_uniform_cross (misses s)
      (misses s).bijective]
  refine evalDist_bind_congr' _ fun g ↦ ?_
  rw [evalDist_bind_bind_swap]
  conv_rhs =>
    rw [evalDist_bind_bind_swap, ← evalDist_bind_bijective_uniform_cross
      (residues (q := q) o s) (residues o s).bijective]
  refine evalDist_bind_congr' _ fun r ↦ ?_
  let E := (Equiv.addRight (change o a g r)).trans rows.symm
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  have ha : rows (E A) = A + change o a g r := rows.apply_symm_apply _
  simp only [encode, batch, ha, vecMul_add, ← phase o a s g r]
  congr 3
  abel

theorem uniform_law :
    evalDist (LearningWithErrors.randomExperiment (binary d N χ) (test o a K)) =
      evalDist (($ᵗ Raw) >>= K) := by
  unfold LearningWithErrors.randomExperiment
  rw [show LearningWithErrors.uniformDistr (binary d N χ) = ($ᵗ Raw) from
    AffineCircular.ordinary_uniformDistr_eq_uniformSample _ _ _ _ _]
  unfold test
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Bits d) (by simp)]
  refine evalDist_bind_congr' _ fun g ↦ ?_
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Vec q N) (by simp)]
  refine evalDist_bind_congr' _ fun r ↦ ?_
  let E := Equiv.addRight ((change o a g r, correction a (g ∘ owner o) r) : Raw)
  exact evalDist_bind_bijective_uniform_cross E E.bijective K

def force (T : Groups N) := test o a (fixed a K (marked T))

noncomputable def cost (T : Groups N) :=
  LearningWithErrors.realAdvantage (binary d N χ) (force o a K T)

theorem force_law (T : Groups N) :
    (𝔼 w : Bits d, Color.value a χ K
      (Finset.univ.filter fun i ↦ w (owner o i) = false ∧ i ∉ T)) =
      Extrapolate.delta (LearningWithErrors.distr (binary d N χ))
        (LearningWithErrors.uniformDistr (binary d N χ)) (force o a K T) := by
  have h : evalDist (Triangle.source a χ d >>= blur o a (fixed a K (marked T))) =
      evalDist (($ᵗ Bits d) >>= fun w ↦
        Triangle.source a χ d >>= fixed a K (flags ∅ T (w ∘ owner o))) := by
    unfold blur
    rw [evalDist_bind_bind_swap]
    exact evalDist_bind_congr' _ fun w ↦ evalDist_bind_congr' _ fun X ↦ combined a K T _ X
  have he (w : Bits d) : Color.value a χ K
      (Finset.univ.filter fun i ↦ w (owner o i) = false ∧ i ∉ T) =
      signed a χ K (flags ∅ T (w ∘ owner o)) := by
    unfold Color.value
    congr 1
    funext i
    by_cases hi : i ∈ T <;> cases hw : w (owner o i) <;> simp [flags, hi, hw]
  simp_rw [he]
  have hr := real_law o a χ (fixed a K (marked T))
  have hu := uniform_law o a χ (fixed a K (marked T))
  unfold LearningWithErrors.realExperiment at hr
  unfold LearningWithErrors.randomExperiment at hu
  unfold Extrapolate.delta Extrapolate.score signed force
  rw [probOutput_congr rfl hr, probOutput_congr rfl hu,
    probOutput_congr rfl h, probOutput_congr rfl (uniform_fixed a K (marked T)),
    BlockBinary.probOutput_bind_uniform_fintype_toReal,
    BlockBinary.probOutput_bind_uniform_fintype_toReal, Finset.expect_sub_distrib,
    Fintype.expect_const, Fintype.expect_eq_sum_div_card]

theorem cost_eq (T : Groups N) :
    |𝔼 w : Bits d, Color.value a χ K
      (Finset.univ.filter fun i ↦ w (owner o i) = false ∧ i ∉ T)| = cost o a χ K T := by
  rw [force_law, cost, advantage_eq_boolDistAdvantage]
  rfl

open Color

theorem small {r : ℕ} [NeZero r] (ε : ℝ) (hb : ∀ T, cost o a χ K T ≤ ε)
    (R : Groups N) (U : Labels r) (hu : U.card ≤ r) :
    |response (grouped (coeff (value a χ K)) (owner o) R) U| ≤ ε := by
  rw [average _ U hu]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun t _ ↦ ?_)
  let T := Finset.univ.filter fun i ↦ i ∉ R ∨ t (owner o i) ∉ first r U.card
  refine le_trans ?_ (hb T)
  rw [← cost_eq]
  apply le_of_eq
  congr 1
  refine Finset.expect_congr rfl fun w _ ↦ ?_
  unfold grouped sumOn
  rw [← expand (value a χ K)]
  congr 1
  ext i
  simp [select, T]
  tauto

noncomputable def remainder (r : ℕ) (L : List (Plan d)) :=
  sumOn (sweep (coeff (value a χ K)) r (L.map owner)) Finset.univ

theorem comparison {r : ℕ} [NeZero r] (L : List (Plan d)) (ε : ℝ) (he : 0 ≤ ε)
    (hb : ∀ o ∈ L, ∀ T, cost o a χ K T ≤ ε) :
    |(Triangle.source a χ d >>= K).boolDistAdvantage (($ᵗ Raw) >>= K) -
      abs (remainder a χ K r L)| ≤ ((1 + 8^r)^L.length - 1) * ε := by
  rw [← clean]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  have hg : value a χ K Finset.univ = sumOn (coeff (value a χ K)) Finset.univ :=
    expand _ _
  rw [hg, ← show (L.map owner).length = L.length from List.length_map owner]
  unfold remainder
  refine sweep_bound _ ε he _ ?_ _
  intro f hf
  obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hf
  exact small o a χ K ε (hb o ho)

end FormalProof4FHE.LWE.GSWOneCircular.Oriented
