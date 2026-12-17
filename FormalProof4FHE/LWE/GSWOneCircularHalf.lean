import FormalProof4FHE.LWE.GSWOneCircularDouble

/-! # Independent high-digit randomization on a fair subset of product rows -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Half
open GSWSelfKey Recycle Restriction High

variable {q d : ℕ} [NeZero q] (a : ℕ)
local notation "N" => d.choose 2
local notation "Raw" => BatchTranscript (ZMod q) d (d.choose 2)
local notation "Flags" => (Triangle.Index d → Bool)

def matchesRow (c : Triangle.Index d) (p : Fin d × Fin d) :=
  ∃ h : p.1 < p.2, Triangle.rank p.1 p.2 h = c

instance (c : Triangle.Index d) : DecidablePred (matchesRow c) :=
  fun _ ↦ by unfold matchesRow; infer_instance

theorem uniquePair (c : Triangle.Index d) : ∃! p, matchesRow c p := by
  obtain ⟨i,j,h,rfl⟩ := Triangle.covers c
  refine ⟨(i,j), ⟨h,rfl⟩, ?_⟩
  rintro ⟨u,v⟩ ⟨k,hk⟩
  exact Prod.ext (Triangle.unique k h hk).1 (Triangle.unique k h hk).2

def pair (c : Triangle.Index d) := Fintype.choose (matchesRow c) (uniquePair c)

theorem pair_rank (i j : Fin d) (h : i < j) :
    pair (Triangle.rank i j h) = (i,j) :=
  (uniquePair _).unique (Fintype.choose_spec _ _) ⟨h,rfl⟩

/-- g guesses the second endpoint independently at each row. -/
def delta (g : Flags) (r : Vec q N) : Masks q d N := fun i c ↦
  (if i = (pair c).1 then 2^a * bit (g c) else 0) -
  (if i = (pair c).2 then 2^a * r c else 0)

def correction (g : Flags) (r : Vec q N) : Vec q N :=
  fun c ↦ -(2^a * bit (g c) * r c)

def noise (w : Flags) (z : Vec q N) : Vec q N :=
  fun c ↦ if w c then 2^a * z c else 0

variable (s : Fin d → Bool)

def misses : Equiv.Perm Flags where
  toFun g c := xor (s (pair c).2) (g c)
  invFun w c := xor (s (pair c).2) (w c)
  left_inv g := by funext c; simp
  right_inv w := by funext c; simp

def residues : Equiv.Perm (Vec q N) where
  toFun r c := if s (pair c).2 then r c + binaryEmbed s (pair c).1
    else -(r c + binaryEmbed s (pair c).1)
  invFun z c := (if s (pair c).2 then z c else -z c) - binaryEmbed s (pair c).1
  left_inv r := by funext c; cases h : s (pair c).2 <;> simp [h]
  right_inv z := by funext c; cases h : s (pair c).2 <;> simp [h]

omit [NeZero q] in
theorem phase (g : Flags) (r : Vec q N) :
    vecMul (binaryEmbed s) (delta a g r) + Triangle.signal a s +
      noise a (misses s g) (residues s r) = correction a g r := by
  funext c
  obtain ⟨i,j,h,rfl⟩ := Triangle.covers c
  simp only [vecMul, dotProduct, Pi.add_apply, delta, pair_rank, mul_sub,
    Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Triangle.signal_rank, noise, misses, residues, Equiv.coe_fn_mk, correction]
  cases hi : s i <;> cases hj : s j <;> cases g (Triangle.rank i j h) <;>
    simp [binaryEmbed, bit, hi, hj] <;> ring

variable (χ : ProbComp (ZMod q)) (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool)

def test (X : Raw) : ProbComp Bool := do
  let g ← $ᵗ Flags
  let r ← $ᵗ Vec q N
  K (X.1 + delta a g r, X.2 + correction a g r)

def blur (X : Raw) : ProbComp Bool := do
  let w ← $ᵗ Flags
  let z ← $ᵗ Vec q N
  K (X.1, X.2 + noise a w z)

theorem real_law :
    evalDist (LearningWithErrors.realExperiment (binary d N χ) (test a K)) =
      evalDist (Triangle.source a χ d >>= blur a K) := by
  simp only [LearningWithErrors.realExperiment, LearningWithErrors.distr, binary,
    embeddedBatchProblem, Triangle.source, bind_assoc, pure_bind, test, blur]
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
      (residues (q := q) s) (residues s).bijective]
  refine evalDist_bind_congr' _ fun r ↦ ?_
  let E := (Equiv.addRight (delta a g r)).trans rows.symm
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  have ha : rows (E A) = A + delta a g r := rows.apply_symm_apply _
  simp only [encode, batch, ha, vecMul_add, ← phase a s g r]
  congr 3
  abel

theorem uniform_law :
    evalDist (LearningWithErrors.randomExperiment (binary d N χ) (test a K)) =
      evalDist (($ᵗ Raw) >>= K) := by
  unfold LearningWithErrors.randomExperiment
  rw [show LearningWithErrors.uniformDistr (binary d N χ) = ($ᵗ Raw) from
    AffineCircular.ordinary_uniformDistr_eq_uniformSample _ _ _ _ _]
  unfold test
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Flags) (by simp)]
  refine evalDist_bind_congr' _ fun g ↦ ?_
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Vec q N) (by simp)]
  refine evalDist_bind_congr' _ fun r ↦ ?_
  let E := Equiv.addRight ((delta a g r, correction a g r) : Raw)
  exact evalDist_bind_bijective_uniform_cross E E.bijective K

theorem cost_eq :
    (Triangle.source a χ d >>= blur a K).boolDistAdvantage (($ᵗ Raw) >>= K) =
      LearningWithErrors.realAdvantage (binary d N χ) (test a K) := by
  rw [advantage_eq_boolDistAdvantage]
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (real_law a χ K), probOutput_congr rfl (uniform_law a χ K)]

noncomputable def gap :=
  (Triangle.source a χ d >>= K).boolDistAdvantage (Triangle.source a χ d >>= blur a K)

theorem comparison :
    |(Triangle.source a χ d >>= K).boolDistAdvantage (($ᵗ Raw) >>= K) - gap a χ K| ≤
      LearningWithErrors.realAdvantage (binary d N χ) (test a K) := by
  rw [← cost_eq]
  unfold gap ProbComp.boolDistAdvantage
  exact (abs_abs_sub_abs_le _ _).trans (by rw [sub_sub_sub_cancel_left])

section Family

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {r : ℕ → ℕ}
  (e : ∀ k, Fin (r k) ⊕ Fin (dimension k - r k) ≃ Fin (dimension k))
  (D : ∀ k, ViewObserver k)

noncomputable def cost (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (r k) ((r k).choose 2) (narrow k))
    (test (cutoff k) (observer e D k))

noncomputable def response (k : ℕ) := gap (cutoff k) (narrow k) (observer e D k)

theorem circular_iff_response
    (lo : ∀ᶠ k in Filter.atTop, Core.width k ≤ r k) (hi : ∀ k, r k ≤ dimension k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hb : negligible (fun k ↦ ENNReal.ofReal (cost e D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (response e D k)) := by
  rw [Core.circular_iff_block e D lo hi hz]
  have h (k : ℕ) : |Core.tableGap e D k - response e D k| ≤ cost e D k :=
    comparison (cutoff k) (narrow k) (observer e D k)
  constructor
  · intro ht
    refine negligible_of_le ?_ (negligible_ofReal_add ht hb)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (h k)).1])
  · intro hr
    refine negligible_of_le ?_ (negligible_ofReal_add hr hb)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (h k)).2])

end Family

end FormalProof4FHE.LWE.GSWOneCircular.Half
