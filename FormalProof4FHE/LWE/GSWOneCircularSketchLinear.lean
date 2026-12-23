import FormalProof4FHE.LWE.GSWOneCircularSketchFamily

/-! # Signed sums of tests on different additive observations -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Sketch
open GSWSampling GSWSelfKey GSWStoredSecurityView LeftoverHash

variable {q n m : ℕ} [NeZero q] {G : Type} [AddCommGroup G] [Fintype G]

def raw (χ : ProbComp (ZMod q)) (F : Bits n → Vec q m) :
    ProbComp (BatchTranscript (ZMod q) n m) := do
  let A ← $ᵗ Mask q n m
  let s ← $ᵗ Bits n
  let e ← ProbComp.sampleIID m χ
  return (A, vecMul (binaryEmbed s) A + F s + e)

noncomputable def accept (X : ProbComp Bool) := Pr[= true | X].toReal

noncomputable def score {α : Type} (X : ProbComp α) (D : α → ProbComp Bool) :=
  accept (X >>= D)

theorem raw_bound (χ : ProbComp (ZMod q)) (F : Bits n → Vec q m)
    (L : Vec q m →+ G) (K : Mask q n m → G → ProbComp Bool) :
    let D := fun x : BatchTranscript (ZMod q) n m ↦ K x.1 (L x.2)
    |score (raw χ F) D - score (raw χ 0) D| ≤ Real.sqrt (Fintype.card G / (2:ℝ)^n) := by
  classical
  intro D
  let : Fintype L.range := Fintype.ofFinite _
  let : SampleableType L.range := SampleableType.ofFintype _
  have hs : Function.Surjective L.rangeRestrict := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  let P := fun x : Mask q n m × L.range ↦ do
    let e ← ProbComp.sampleIID m χ
    K x.1 (x.2.val + L e)
  have he (f : Bits n → Vec q m) :
      evalDist (raw χ f >>= D) = evalDist (hashed (hash L.rangeRestrict f) >>= P) := by
    simp [raw, D, hashed, hash, P, monad_norm]
  unfold score accept
  rw [probOutput_congr rfl (he F), probOutput_congr rfl (he 0)]
  refine (compare _ hs F P).trans ?_
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)) (by positivity))

theorem linear {α ι : Type} [Fintype α] [Fintype ι] (X : ProbComp α)
    (D : α → ProbComp Bool) (c : ι → ℝ) (K : ι → α → ProbComp Bool)
    (h : ∀ x, accept (D x) = ∑ i, c i * accept (K i x)) :
    score X D = ∑ i, c i * score X (K i) := by
  have expand (A : α → ProbComp Bool) :
      score X A = ∑ x, Pr[= x | X].toReal * accept (A x) := by
    unfold score accept
    rw [probOutput_bind_eq_sum_fintype, ENNReal.toReal_sum (fun _ _ ↦
      ENNReal.mul_ne_top probOutput_ne_top probOutput_ne_top)]
    simp only [ENNReal.toReal_mul]
  simp only [expand, h, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ mul_left_comm _ _ _

variable (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q)) (D : Observer g n p)

theorem raw_advantage :
    advantage g n p χ D =
      |score (raw χ (signal g p)) (liftObserver g n p D) -
       score (raw χ 0) (liftObserver g n p D)| := by
  have hr : evalDist (real g n p χ >>= D) =
      evalDist (raw χ (signal g p) >>= liftObserver g n p D) := by
    refine (SharedRandomness.evalDist_bind_eq_of_evalDist_eq (real_normalized g n p χ) D).trans ?_
    simp only [raw, fixedRealView, GSWBinaryRandomization.realView, bind_assoc, pure_bind]
    rw [evalDist_bind_bind_swap]
    rfl
  have hz : evalDist (zero g n p χ >>= D) =
      evalDist (raw χ 0 >>= liftObserver g n p D) := by
    simp [zero, raw, LearningWithErrors.distr, binary, embeddedBatchProblem, liftObserver, monad_norm]
  unfold advantage ProbComp.boolDistAdvantage score accept
  rw [probOutput_congr rfl hr, probOutput_congr rfl hz]

theorem signed_bound {ι : Type} [Fintype ι] (c : ι → ℝ)
    (L : ι → Vec q (errorCount g n p) →+ G)
    (K : ι → Mask q n (errorCount g n p) → G → ProbComp Bool)
    (h : ∀ A b, accept (D (storeTranscript g (A,b))) = ∑ i, c i * accept (K i A (L i b))) :
    advantage g n p χ D ≤ (∑ i, |c i|) * Real.sqrt (Fintype.card G / (2:ℝ)^n) := by
  let H := fun i (x : BatchTranscript (ZMod q) n (errorCount g n p)) ↦ K i x.1 (L i x.2)
  have he := fun X ↦ linear X (liftObserver g n p D) c H (fun x ↦ h x.1 x.2)
  rw [raw_advantage, he, he, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (raw_bound χ (signal g p) (L i) (K i)) (abs_nonneg _)

end FormalProof4FHE.LWE.GSWOneCircular.Sketch
