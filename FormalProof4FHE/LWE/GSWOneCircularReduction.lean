import FormalProof4FHE.LWE.GSWOneCircular
import FormalProof4FHE.LWE.NoiseFlooding

/-! # From public phase approximations to fresh joint transcripts
Only the reduction sees the helper block. Its rows and the output block
come from a single binary-secret challenge. -/

open Matrix OracleComp
open scoped FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.Reduction
open GSWTranscriptCompiler

variable {q n r m : ℕ} [NeZero q]
abbrev Tape (q n r m : ℕ) :=
  (Fin n → Bool) × BatchTranscript (ZMod q) n r × (Fin m → ZMod q)

abbrev Target (q n m : ℕ) := (Fin n → Bool) → Fin m → ZMod q

variable (C : Compiler (ZMod q) n r m) (F : Target q n m)
  (χ : ProbComp (ZMod q)) (R rounds : ℕ)

def aux (r m : ℕ) (bits : Fin n → Bool) :
    ProbComp (BatchTranscript (ZMod q) n r × (Fin m → ZMod q)) := do
  let A ← $ᵗ Matrix (Fin n) (Fin r) (ZMod q)
  let e ← ProbComp.sampleIID r χ
  let f ← ProbComp.sampleIID m χ
  return ((A, vecMul (GSWSelfKey.binaryEmbed bits) A + e), f)

def tapes (n r m : ℕ) : ProbComp (Tape q n r m) := do
  let bits ← $ᵗ (Fin n → Bool)
  let other ← aux χ r m bits
  return (bits, other)

def residual (t : Tape q n r m) : Fin m → ZMod q :=
  t.2.2 + (C t.2.1).2 + vecMul (GSWSelfKey.binaryEmbed t.1) (C t.2.1).1 - F t.1

def emit (bits : Fin n → Bool) (A : Matrix (Fin n) (Fin m) (ZMod q))
    (e : Fin m → ZMod q) : BatchTranscript (ZMod q) n m :=
  (A, vecMul (GSWSelfKey.binaryEmbed bits) A + F bits + e)

def draw (bits : Fin n → Bool) (d : Fin m → ZMod q) :
    ProbComp (BatchTranscript (ZMod q) n m) := do
  let A ← $ᵗ Matrix (Fin n) (Fin m) (ZMod q)
  let e ← ProbComp.sampleIID m (UniformInterval.sample q R rounds)
  return emit F bits A (d + e)

def transform (x : BatchTranscript (ZMod q) n (r + m)) :=
  NoiseFlooding.flood (UniformInterval.sample q R rounds) (sourceEquiv C x).2

theorem uniform :
    evalDist (($ᵗ BatchTranscript (ZMod q) n (r + m)) >>= transform C R rounds) =
      evalDist ($ᵗ BatchTranscript (ZMod q) n m) := by
  let E := (sourceEquiv C).trans (Equiv.prodComm _ _)
  have h := evalDist_map_eq_of_evalDist_eq (evalDist_map_bijective_uniform_cross (α := BatchTranscript (ZMod q) n (r + m)) E E.bijective)
    Prod.fst
  rw [evalDist_map_fst_uniformSample_prod] at h
  have h' := SharedRandomness.evalDist_bind_eq_of_evalDist_eq h
    (NoiseFlooding.flood (UniformInterval.sample q R rounds))
  have hu := NoiseFlooding.uniform_evalDist n m ($ᵗ (Fin n → ZMod q))
    (UniformInterval.sample q R rounds) _ (UniformInterval.sample_total q R rounds)
  have hu' (η : ProbComp (ZMod q)) : LearningWithErrors.uniformDistr
      (batchProblem n m ($ᵗ (Fin n → ZMod q)) η) = ($ᵗ BatchTranscript (ZMod q) n m) :=
    AffineCircular.ordinary_uniformDistr_eq_uniformSample n m _ id η
  rw [hu', hu'] at hu
  simpa only [bind_map_left, Function.comp_def] using! h'.trans hu

theorem shifted (bits : Fin n → Bool) (X : BatchTranscript (ZMod q) n r)
    (f : Fin m → ZMod q) :
    evalDist (do
      let A ← $ᵗ Matrix (Fin n) (Fin m) (ZMod q)
      NoiseFlooding.flood (UniformInterval.sample q R rounds)
        (simulate C (X, A, vecMul (GSWSelfKey.binaryEmbed bits) A + f)).2) =
    evalDist (draw F R rounds bits (residual C F (bits, X, f))) := by
  let E := Equiv.subRight (C X).1
  unfold draw
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  refine evalDist_bind_congr' _ fun e ↦ ?_
  simp only [E, Equiv.subRight_apply, simulate, emit, residual, vecMul_sub]
  congr 3
  abel

theorem normalized :
    evalDist (LearningWithErrors.distr (binary n (r + m) χ) >>= transform C R rounds) =
    evalDist (tapes χ n r m >>= fun t ↦ draw F R rounds t.1 (residual C F t)) := by
  let K := fun x : TwoBlock.Transcript (ZMod q) n r m ↦
    NoiseFlooding.flood (UniformInterval.sample q R rounds)
      (simulate C (TwoBlock.toTranscriptPair x)).2
  have hs := SharedRandomness.evalDist_bind_eq_of_evalDist_eq
    (TwoBlock.split_real_evalDist n r m ($ᵗ (Fin n → Bool)) GSWSelfKey.binaryEmbed χ) K
  simp only [bind_assoc, pure_bind] at hs
  refine hs.trans ?_
  simp only [LearningWithErrors.distr, TwoBlock.problem, TwoBlock.heterogeneousProblem, bind_assoc, pure_bind]
  rw [evalDist_bind_bind_swap]
  simp only [tapes, bind_assoc, pure_bind]
  refine evalDist_bind_congr' _ fun bits ↦ ?_
  rw [evalDist_bind, ← FiniteProduct.evalDist_independent_uniform_product, ← evalDist_bind]
  simp only [aux, bind_assoc, pure_bind]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun e ↦ ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun f ↦ ?_
  exact shifted C F R rounds bits (A, vecMul (GSWSelfKey.binaryEmbed bits) A + e) f

def bad (B : ℕ) (t : Tape q n r m) : Prop :=
  ∃ i, B < (LatticeCrypto.centeredRepr (residual C F t i)).natAbs

noncomputable def loss (m R rounds B : ℕ) : ℝ :=
  m * ((B : ℝ) / (2 * R + 1) + 2 * (1 / 2 : ℝ) ^ rounds)

theorem good (B : ℕ) (t : Tape q n r m) (h : ¬bad C F B t) :
    tvDist (draw F R rounds t.1 (residual C F t)) (draw F R rounds t.1 0) ≤
      loss m R rounds B := by
  unfold draw
  simp only [zero_add]
  apply tvDist_bind_left_le_const'
  intro A
  have hi := FiniteProduct.tvDist_add_fin_mOfFn_le_sum m
    (UniformInterval.sample q R rounds) (residual C F t)
  have hd := (tvDist_map_le (emit F t.1 A) _ _).trans hi
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at hd
  refine hd.trans ?_
  unfold loss
  refine le_trans (b := ∑ _ : Fin m, ((B : ℝ) / (2 * R + 1) + 2 * (1 / 2 : ℝ) ^ rounds)) ?_ (by simp [mul_add])
  refine Finset.sum_le_sum fun i _ ↦ (UniformInterval.sample_shift_le_centered _ _ _ _).trans ?_
  have hb : (LatticeCrypto.centeredRepr (residual C F t i)).natAbs ≤ B := Nat.le_of_not_gt (fun hi ↦ h ⟨i, hi⟩)
  gcongr

theorem distance (B : ℕ) :
    tvDist (tapes χ n r m >>= fun t ↦ draw F R rounds t.1 (residual C F t))
      (tapes χ n r m >>= fun t ↦ draw F R rounds t.1 0) ≤
      loss m R rounds B + Pr[bad C F B | tapes χ n r m].toReal := by
  classical
  let patch := fun t ↦ if bad C F B t then draw F R rounds t.1 (residual C F t)
    else draw F R rounds t.1 0
  refine (tvDist_triangle _ (tapes χ n r m >>= patch) _).trans (add_le_add ?_ ?_)
  · apply tvDist_bind_left_le_const'
    intro t
    unfold patch
    split
    · simp only [tvDist_self]
      unfold loss
      positivity
    · exact good C F R rounds B t ‹_›
  · apply tvDist_bind_left_event_le
    intro t ht
    simp [patch, ht]

def reduce (D : BatchTranscript (ZMod q) n m → ProbComp Bool)
    (x : BatchTranscript (ZMod q) n (r + m)) :=
  transform C R rounds x >>= D

theorem compare (B : ℕ) (D : BatchTranscript (ZMod q) n m → ProbComp Bool) :
    (($ᵗ (Fin n → Bool) >>= fun bits ↦ draw F R rounds bits 0) >>= D).boolDistAdvantage
      (($ᵗ BatchTranscript (ZMod q) n m) >>= D) ≤
      loss m R rounds B + Pr[bad C F B | tapes χ n r m].toReal +
        LearningWithErrors.realAdvantage (binary n (r + m) χ) (reduce C R rounds D) := by
  have ht : evalDist (tapes χ n r m >>= fun t ↦ draw F R rounds t.1 0) =
      evalDist (($ᵗ (Fin n → Bool)) >>= fun bits ↦ draw F R rounds bits 0) := by
    simp only [tapes, bind_assoc, pure_bind]
    refine evalDist_bind_congr' _ fun bits ↦ ?_
    exact SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp) _
  have hr := SharedRandomness.evalDist_bind_eq_of_evalDist_eq (normalized C F χ R rounds) D
  have hu := SharedRandomness.evalDist_bind_eq_of_evalDist_eq (uniform C R rounds) D
  simp only [bind_assoc] at hr hu
  rw [advantage_eq_boolDistAdvantage]
  unfold LearningWithErrors.realExperiment LearningWithErrors.randomExperiment reduce
  rw [show LearningWithErrors.uniformDistr (binary n (r + m) χ) =
    ($ᵗ BatchTranscript (ZMod q) n (r + m)) from
    AffineCircular.ordinary_uniformDistr_eq_uniformSample _ _ _ _ _]
  have hd := (tvDist_bind_right_le D _ _).trans (distance C F χ R rounds B)
  rw [tvDist_comm] at hd
  have hb := (abs_probOutput_toReal_sub_le_tvDist _ _).trans hd
  have he := SharedRandomness.evalDist_bind_eq_of_evalDist_eq ht D
  unfold ProbComp.boolDistAdvantage
  rw [← probOutput_congr rfl he, probOutput_congr rfl hr, probOutput_congr rfl hu]
  simp only [bind_assoc] at hb
  simp only [bind_assoc]
  exact (abs_sub_le _ _ _).trans (add_le_add hb le_rfl)

end FormalProof4FHE.LWE.GSWOneCircular.Reduction
