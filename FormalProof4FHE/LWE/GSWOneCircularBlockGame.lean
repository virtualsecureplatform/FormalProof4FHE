import FormalProof4FHE.LWE.GSWOneCircularBlock

/-! # Embed a fresh binary LWE challenge in a block of simulated masks -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Carry.Interval.Block

variable {q n d r : ℕ} [NeZero q]

abbrev Masks (q n r : ℕ) := Matrix (Fin n) (Fin r) (ZMod q)
abbrev Search (q n r : ℕ) := BatchTranscript (ZMod q) n r → Projection n r

variable (f : Fin d → Fin n)

def insert (B : Masks q d r) (A : Masks q n r) : Masks q n r :=
  Matrix.of fun i j ↦ if ∃ t, f t = i then ∑ t, if f t = i then B t j else 0 else A i j

omit [NeZero q] in
theorem inserted (hf : Function.Injective f) (B : Masks q d r) (A : Masks q n r) :
    select f (insert f B A) = B := by
  ext t j
  simp [select, insert, hf.eq_iff]

omit [NeZero q] in
theorem restore (hf : Function.Injective f) (B : Masks q d r) (A : Masks q n r) :
    insert f (select f A) (insert f B A) = A := by
  ext i j
  by_cases h : ∃ t, f t = i
  · obtain ⟨t, rfl⟩ := h
    simp [insert, hf.eq_iff, select]
  · simp [insert, h]

def swap (hf : Function.Injective f) :
    Masks q d r × Masks q n r ≃ Masks q n r × Masks q d r where
  toFun x := (insert f x.1 x.2, select f x.2)
  invFun y := (select f y.1, insert f y.2 y.1)
  left_inv x := by simp [inserted f hf, restore f hf]
  right_inv y := by simp [inserted f hf, restore f hf]

theorem insert_uniform (hf : Function.Injective f) :
    evalDist (do
      let B ← $ᵗ Masks q d r
      let A ← $ᵗ Masks q n r
      pure (insert f B A)) = evalDist ($ᵗ Masks q n r) := by
  let σ := swap (q := q) (r := r) f hf
  have h := (evalDist_map_eq_of_evalDist_eq
    (FiniteProduct.evalDist_independent_uniform_product
      (first := Masks q d r) (second := Masks q n r)) σ).trans
    (evalDist_map_bijective_uniform_cross (α := Masks q d r × Masks q n r) σ σ.bijective)
  have hh := evalDist_map_eq_of_evalDist_eq h Prod.fst
  rw [evalDist_map_fst_uniformSample_prod] at hh
  simpa [σ, swap, monad_norm] using hh

variable (search : Search q n r) (χ : ProbComp (ZMod q)) (B : ℕ)

def simulate (A : Masks q n r) : ProbComp (BatchTranscript (ZMod q) n r) := do
  let s ← $ᵗ (Fin n → Bool)
  let e ← ProbComp.sampleIID r χ
  return (A, vecMul (GSWSelfKey.binaryEmbed s) A + e)

def trial (x : BatchTranscript (ZMod q) d r) : ProbComp Bool := do
  let A ← $ᵗ Masks q n r
  let X ← simulate χ (insert f x.1 A)
  return decide (reject X (search X) f B x.2)

variable (η : ProbComp (ZMod q))

theorem real_zero (hf : Function.Injective f) (he : ∀ e ∈ support η, mag e ≤ B) :
    Pr[= true | LearningWithErrors.realExperiment (binary d r η) (trial f search χ B)] = 0 := by
  rw [← probEvent_eq_eq_probOutput]
  apply probEvent_eq_zero_iff.mpr
  intro out hout
  simp only [LearningWithErrors.realExperiment, LearningWithErrors.distr, binary,
    embeddedBatchProblem, trial, simulate, bind_assoc, pure_bind, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at hout
  obtain ⟨C, _, s, _, e, he', A, _, bits, _, errors, _, rfl⟩ := hout
  intro hy
  obtain ⟨hs, hbig⟩ := of_decide_eq_true hy
  have h := real_small _ _ f B hs s e (fun j ↦ he _
    (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he' j))
  rw [inserted f hf] at h
  exact h.not_ge hbig

def training (n r : ℕ) : ProbComp (BatchTranscript (ZMod q) n r) :=
  Prod.snd <$> Pair.instanceDraw n r χ

theorem training_law :
    evalDist (($ᵗ Masks q n r) >>= simulate χ) = evalDist (training χ n r) := by
  simp only [training, Pair.instanceDraw, map_eq_bind_pure_comp, Function.comp_def,
    bind_assoc, pure_bind]
  exact evalDist_bind_bind_swap _ _ _

def experiment (n r : ℕ) : ProbComp (BatchTranscript (ZMod q) n r × (Fin r → ZMod q)) := do
  let X ← training χ n r
  let y ← $ᵗ (Fin r → ZMod q)
  return (X, y)

def detects (x : BatchTranscript (ZMod q) n r × (Fin r → ZMod q)) :=
  reject x.1 (search x.1) f B x.2

theorem uniform_law (hf : Function.Injective f) :
    evalDist (LearningWithErrors.randomExperiment (binary d r η) (trial f search χ B)) =
    evalDist ((fun x ↦ decide (reject x.1 (search x.1) f B x.2)) <$> experiment χ n r) := by
  let K := fun (X : BatchTranscript (ZMod q) n r) ↦ do
    let y ← $ᵗ (Fin r → ZMod q)
    return decide (reject X (search X) f B y)
  have hx := SharedRandomness.evalDist_bind_eq_of_evalDist_eq
    (insert_uniform (q := q) (r := r) f hf) (simulate χ)
  have hh := SharedRandomness.evalDist_bind_eq_of_evalDist_eq
    (hx.trans (training_law (q := q) (n := n) (r := r) χ)) K
  simp only [bind_assoc, pure_bind] at hh
  simp only [LearningWithErrors.randomExperiment, LearningWithErrors.uniformDistr,
    binary, embeddedBatchProblem, trial, experiment, map_eq_bind_pure_comp,
    Function.comp_def, bind_assoc, pure_bind]
  refine Eq.trans ?_ hh
  refine evalDist_bind_congr' _ fun C ↦ ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  exact evalDist_bind_bind_swap _ _ _

noncomputable def cost : ENNReal :=
  ENNReal.ofReal (LearningWithErrors.realAdvantage (binary d r η) (trial f search χ B))

theorem detects_eq (hf : Function.Injective f) (he : ∀ e ∈ support η, mag e ≤ B) :
    Pr[detects f search B | experiment χ n r] = cost f search χ B η := by
  unfold cost
  rw [advantage_eq_boolDistAdvantage]
  unfold ProbComp.boolDistAdvantage
  rw [real_zero f search χ B η hf he, probOutput_congr rfl (uniform_law f search χ B η hf),
    probOutput_map, ENNReal.toReal_zero, zero_sub, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal probEvent_ne_top]
  simp
  rfl

theorem translate (z : BatchTranscript (ZMod q) n r → Fin r → ZMod q) :
    evalDist ((fun x ↦ (x.1, x.2 + z x.1)) <$> experiment χ n r) =
      evalDist (experiment χ n r) := by
  simp only [experiment, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  refine evalDist_bind_congr' _ fun X ↦ ?_
  exact evalDist_bind_bijective_uniform_cross (fun y ↦ y + z X)
    (Equiv.addRight (z X)).bijective (fun y ↦ pure (X, y))

variable (u v : Fin n) (E : ℕ) (part : Partition u v d)

theorem success_le (hb : 4 * B ≤ E) (he : ∀ e ∈ support η, mag e ≤ B) :
    Pr[fun X ↦ Pass X (search X) u v E | training χ n r] ≤
      (∑ b, cost (part.atBlock b) search χ B η) +
      (∑ b, cost (part.atBlock b) search χ B η) := by
  classical
  have hz : ∀ X : BatchTranscript (ZMod q) n r, ∃ z : Fin r → ZMod q,
      Pass X (search X) u v E → q ≤ 4 * mag (phase (search X) z) := by
    intro X
    by_cases hp : Pass X (search X) u v E
    · obtain ⟨z, hz⟩ := far X (search X) u v E hp
      exact ⟨z, fun _ ↦ hz⟩
    · exact ⟨0, fun h ↦ (hp h).elim⟩
  choose z hz using hz
  let shift := fun x : BatchTranscript (ZMod q) n r × (Fin r → ZMod q) ↦ (x.1, x.2 + z x.1)
  let event := fun x ↦ ∃ b ∈ Finset.univ, detects (part.atBlock b) search B x
  have hsum : Pr[event | experiment χ n r] ≤ ∑ b, cost (part.atBlock b) search χ B η := by
    refine (probEvent_exists_finset_le_sum _ _ (fun b ↦ detects (part.atBlock b) search B)).trans ?_
    apply Finset.sum_le_sum
    intro b _
    have hf : Function.Injective (part.atBlock b) :=
      fun _ _ h ↦ congrArg Prod.snd (part.pos.injective h)
    exact (detects_eq _ _ _ _ _ hf he).le
  have hinv := probEvent_congr' (p := event) (q := event) (fun _ _ ↦ Iff.rfl) (translate χ z)
  rw [probEvent_map] at hinv
  have hfst : evalDist (Prod.fst <$> experiment χ n r) = evalDist (training χ n r) := by
    simp only [experiment, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    conv_rhs => rw [← bind_pure (training χ n r)]
    refine evalDist_bind_congr' _ fun X ↦ ?_
    exact SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp) _
  let passes := fun X ↦ Pass X (search X) u v E
  have hp := probEvent_congr' (p := passes) (q := passes) (fun _ _ ↦ Iff.rfl) hfst
  rw [probEvent_map] at hp
  refine hp.symm.le.trans (le_trans ?_ ((probEvent_or_le (experiment χ n r) event
    (fun x ↦ event (shift x))).trans (add_le_add hsum (hinv.le.trans hsum))))
  apply probEvent_mono''
  intro x hx
  obtain ⟨b, hsmall⟩ := exists_small _ _ _ _ _ part B hb hx
  rcases separated x.1 (search x.1) _ B hsmall (z x.1) (hz x.1 hx) x.2 with h | h
  · exact Or.inl ⟨b, Finset.mem_univ b, h⟩
  · exact Or.inr ⟨b, Finset.mem_univ b, h⟩

end FormalProof4FHE.LWE.GSWOneCircular.Carry.Interval.Block
