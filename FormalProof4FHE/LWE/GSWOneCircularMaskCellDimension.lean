import FormalProof4FHE.LWE.GSWOneCircularMaskCellBlock

/-! # Padding binary LWE dimensions within the Boolean circuit model -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Block.Dimension
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate
open Reorder.Block.Fixed.Circuit

variable {q n d m w : ℕ} [NeZero q] (e : Fin d ⊕ Fin (n-d) ≃ Fin n)
  (χ : ProbComp (ZMod q))
local notation "Large" => BatchTranscript (ZMod q) n m
local notation "Base" => BatchTranscript (ZMod q) d m
local notation "Coins" => Bits (n-d) × Masks q (n-d) m

def expand (t : Coins) (x : Base) : Large :=
  (masks e (x.1,t.2), x.2 + vecMul (binaryEmbed t.1) t.2)

omit [NeZero q] in
theorem coordinate (hq : q = 2^w) (t : Coins) (i : Index n m w) :
    Builds (batch q d m w) {fun x ↦ bit i (expand e t x)} w := by
  rcases i with ⟨_|i,j,u⟩
  · exact Reorder.Block.Fixed.Circuit.add (S := batch q d m w) hq (fun x ↦ x.2 j) (vecMul (binaryEmbed t.1) t.2 j)
      (fun v hv ↦ Reorder.Block.Fixed.Circuit.single (S := batch q d m w) ⟨(none,j,⟨v,hv⟩),rfl⟩) u
  obtain ⟨a,rfl⟩ := e.surjective i
  have he (x : Base) : (expand e t x).1 (e a) = Sum.elim x.1 t.2 a := by
    change join e _ (x.1,t.2) (e a) = _
    simp [join]
  simp only [bit,he]
  cases a with
  | inl r =>
    exact .budget (Reorder.Block.Fixed.Circuit.single (S := batch q d m w) ⟨(some r,j,u),rfl⟩) (Nat.zero_le _)
  | inr r => exact .budget (.constant _ ((word w (t.2 r j)).getLsbD u)) (Nat.zero_le _)

omit [NeZero q] in
theorem prep (hq : q = 2^w) (t : Coins) :
    Builds (batch q d m w) (pull (expand e t) (batch q n m w)) ((n+1)*m*w*w) := by
  unfold pull batch
  rw [← Set.range_comp]
  simpa only [Index,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,mul_assoc,
    Function.comp_def,batch] using bank _ (coordinate e hq t)

def test (f : Large → Bool) :=
  Prefix.padWith e (fun _ x ↦ pure (f x))

theorem compile (hq : q = 2^w) {f : Large → Bool} {b : ℕ} (hf : Builds (batch q n m w) {f} b) :
    Mixture (batch q d m w) (test e f) ((n+1)*m*w*w+b) := by
  let coins : ProbComp (Coins) := do
    let y ← $ᵗ Bits (n-d)
    let B ← $ᵗ Masks q (n-d) m
    pure (y,B)
  have he : test e f = fun x ↦ coins >>= fun t ↦ pure (f (expand e t x)) := by
    funext x
    simp only [coins,test,Prefix.padWith,bind_assoc,pure_bind,expand]
  rw [he]
  apply of_coins coins (fun t ↦ f ∘ expand e t)
  intro t
  have h := hf.subst (expand e t)
  rw [show pull (expand e t) {f} = {f ∘ expand e t} from Set.image_singleton] at h
  exact .series (prep e hq t) h

theorem same (f : Large → Bool) :
    LearningWithErrors.realAdvantage (binary n m χ) (fun x ↦ pure (f x)) =
      LearningWithErrors.realAdvantage (binary d m χ) (test e f) := by
  let K := fun (_ : Bits n) (x : Large) ↦ (pure (f x) : ProbComp Bool)
  have hr := Prefix.realWith e χ K (fun _ _ ↦ rfl)
  have hu := Prefix.uniformWith e χ K
  have h1 : evalDist (LearningWithErrors.realExperiment (binary d m χ) (test e f)) =
      evalDist (LearningWithErrors.realExperiment (binary n m χ) (fun x ↦ pure (f x))) := by
    refine hr.trans ?_
    simp only [Pair.instanceDraw,K,LearningWithErrors.realExperiment,LearningWithErrors.distr,
      binary,embeddedBatchProblem,bind_assoc,pure_bind]
    exact evalDist_bind_bind_swap _ _ _
  have h2 : evalDist (LearningWithErrors.randomExperiment (binary d m χ) (test e f)) =
      evalDist (LearningWithErrors.randomExperiment (binary n m χ) (fun x ↦ pure (f x))) := by
    refine hu.trans ?_
    simp only [K,LearningWithErrors.randomExperiment,LearningWithErrors.uniformDistr,
      binary,embeddedBatchProblem]
    refine (SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero ($ᵗ Bits (n-d)) (by simp)
      (($ᵗ Large) >>= fun x ↦ pure (f x))).trans ?_
    simp only [bind_assoc,pure_bind]
    exact (split_draw (Equiv.refl Large) (fun x ↦ pure (f x))).symm
  rw [advantage_eq_boolDistAdvantage,advantage_eq_boolDistAdvantage]
  change |(Pr[= true | _]).toReal - (Pr[= true | _]).toReal| =
    |(Pr[= true | _]).toReal - (Pr[= true | _]).toReal|
  rw [probOutput_congr rfl h1,probOutput_congr rfl h2]

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

theorem raise_dimension {r : ℕ → ℕ} (h : ∀ k, r k ≤ dimension k) (hl : Hard r) :
    Hard dimension := by
  intro P F hf
  have hb (k : ℕ) : ∃ f : Input r k → Bool, Builds (inputs r k) {f} ((budget P).eval k) ∧
      Reorder.Block.Fixed.Circuit.cost dimension k (F k) ≤ Reorder.Block.Fixed.Circuit.cost r k f := by
    let E := Prefix.splitAt (h k)
    have hc := compile E (show modulus k = 2^width k by unfold modulus width; rfl) (hf k)
    let L := binary (r k) (count k + count k) (narrow k)
    obtain ⟨f,hf',he⟩ := fix _ hc (LearningWithErrors.distr L) (LearningWithErrors.uniformDistr L)
    rw [budget_eval]
    refine ⟨f,hf'.budget ?_,?_⟩
    · rw [mul_add,add_mul,add_mul]
      omega
    · rw [Reorder.Block.Fixed.Circuit.cost,Reorder.Block.Fixed.Circuit.cost,same E,advantage_eq_boolDistAdvantage,advantage_eq_boolDistAdvantage]
      exact he
  choose f hf' he using hb
  exact negligible_of_le (fun k ↦ ENNReal.ofReal_le_ofReal (he k)) (hl (budget P) f hf')

theorem circular_iff {r : ℕ → ℕ} (h : ∀ k, r k < dimension k)
    (A : ∀ k, ViewObserver k) {P : Polynomial ℕ} (hd : Small A P) (hl : Hard r) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (A k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remaining A h k|) :=
  Block.circular_iff A h hd
    (IntervalCover.Circuit.hard_double.mpr (raise_dimension (fun k ↦ (h k).le) hl))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Block.Dimension
