import FormalProof4FHE.LWE.GSWOneCircularNativePadGame

/-! # Conditional acceptance on a block of any binary LWE dimension -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeBlock
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage

variable (k : ℕ) (d : ℕ → ℕ)
local notation "n" => d k
local notation "raw" => batch (modulus k) (d k) (count k) (width k)
local notation "blockBatch" => BatchTranscript (ZMod (modulus k)) (d k) (count k)
local notation "blockInput" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Input d k
local notation "halves" => splitEquiv (ZMod (modulus k)) (d k) (count k) (count k)
local notation "trial" => Tangent.Twin.fixed (narrow k) (count k)
local notation "fair" => ($ᵗ (BatchTranscript (ZMod (modulus k)) (d k) (count k)))

def paired (f g : blockBatch → Bool) (X : blockInput) :=
  f (halves X).1 && g (halves X).2

theorem compiled {f g : blockBatch → Bool} {b : ℕ}
    (hf : Builds raw {f} b) (hg : Builds raw {g} b) :
    Builds (inputs d k) {paired k d f g} (b+b+1) := by
  have hl : Builds (inputs d k) (pull (fun X ↦ (halves X).1) raw) 0 := by
    apply Builds.wires
    rintro _ ⟨_,⟨⟨i,j,d⟩,rfl⟩,rfl⟩
    exact ⟨(i,Fin.castAdd (count k) j,d),by cases i <;> rfl⟩
  have hr : Builds (inputs d k) (pull (fun X ↦ (halves X).2) raw) 0 := by
    apply Builds.wires
    rintro _ ⟨_,⟨⟨i,j,d⟩,rfl⟩,rfl⟩
    exact ⟨(i,Fin.natAdd (count k) j,d),by cases i <;> rfl⟩
  have ha := hl.series (hf.subst (fun X ↦ (halves X).1))
  have hb := hr.series (hg.subst (fun X ↦ (halves X).2))
  simp only [pull,Set.image_singleton,zero_add] at ha hb
  exact combine ha hb (· && ·)

def testBit (f : blockBatch → Bool) := fun X ↦ (pure (f X) : ProbComp Bool)

noncomputable def fixedRate (f : blockBatch → Bool) (s : Bits n) :=
  Extrapolate.score (Tangent.Twin.fixed (narrow k) (count k) s) (testBit k d f)

noncomputable def uniformRate (f : blockBatch → Bool) :=
  Extrapolate.score ($ᵗ blockBatch) (testBit k d f)

theorem cross_cost (f g : blockBatch → Bool) :
    |(𝔼 s, fixedRate k d f s * fixedRate k d g s) - uniformRate k d f * uniformRate k d g| =
      cost d k (paired k d f g) := by
  have he : Tangent.Twin.run (both (testBit k d f) (testBit k d g)) =
      fun X ↦ (pure (paired k d f g X) : ProbComp Bool) := by
    funext X
    simp only [Tangent.Twin.run,Function.uncurry,both,Tangent.gate,testBit,paired]
    cases f (halves X).1 <;> simp
  have hh := cross (narrow k) (testBit k d f) (testBit k d g)
  rw [he] at hh
  rw [cost,advantage_eq_boolDistAdvantage]
  exact congrArg (fun x : ℝ ↦ |x|) hh.symm

def Bound (b : ℕ) (δ : ℝ) :=
  ∀ t : blockInput → Bool, Builds (inputs d k) {t} (b+b+1) → cost d k t ≤ δ

theorem unitScore (P : ProbComp (blockBatch)) :
    Extrapolate.score P (testBit k d (fun _ ↦ true)) = 1 := by
  rw [Extrapolate.score,PartialSearch.event]
  simp [testBit,expectation_const]

theorem moment {f : blockBatch → Bool} {b : ℕ} (hf : Builds raw {f} b)
    {δ : ℝ} (hb : Bound k d b δ) :
    (𝔼 s, (fixedRate k d f s - uniformRate k d f)^2) ≤ 3*δ := by
  have h₁ := hb _ (compiled k d hf ((Builds.constant raw true).budget (Nat.zero_le b)))
  have h₂ := hb _ (compiled k d hf hf)
  rw [← cross_cost k d] at h₁ h₂
  have ht (s : Bits n) : fixedRate k d (fun _ ↦ true) s = 1 := unitScore k d _
  have hu : uniformRate k d (fun _ ↦ true) = 1 := unitScore k d _
  simp only [ht,hu,mul_one] at h₁
  have ha : uniformRate k d f ≤ 1 := by
    simpa only [uniformRate,Extrapolate.score,ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top
        (show Pr[= true | ($ᵗ blockBatch) >>= testBit k d f] ≤ 1 from probOutput_le_one)
  have hn : 0 ≤ uniformRate k d f := ENNReal.toReal_nonneg
  have hx := mul_le_mul_of_nonneg_right (abs_le.mp h₁).1 hn
  have hy := mul_le_mul_of_nonneg_left ha ((abs_nonneg _).trans h₁)
  simp only [sub_sq]
  simp only [Finset.expect_add_distrib,Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty,← Finset.expect_mul,← Finset.mul_expect,sq]
  linarith only [le_of_abs_le h₂,hx,hy]

/-- The observer may depend arbitrarily on a small label of the secret.
Use the doubled ordinary sample bound to control all conditional biases. -/
theorem short_label {L : Type} [Fintype L] (z : Bits n → L) (F : L → (blockBatch → ProbComp Bool))
    {r : ℕ} (hf : ∀ l, Mixture raw (F l) r) {δ : ℝ} (h : Bound k d r δ) :
    (𝔼 s, |score (trial s) (F (z s)) - score fair (F (z s))|) ≤
      Real.sqrt ((Fintype.card L:ℝ) * (3*δ)) := by
  obtain ⟨f,hf',he⟩ := NativeHints.for_labels z F hf (fun _ s ↦ trial s) (fun _ _ ↦ fair)
  let g := fun l s ↦ |fixedRate k d (f l) s - uniformRate k d (f l)|
  refine he.trans ?_
  change (𝔼 s, g (z s) s) ≤ _
  apply Real.le_sqrt (Finset.expect_nonneg (fun _ _ ↦ abs_nonneg _)) ?_ |>.mpr
  · refine (HelperEntropy.square_mean Finset.univ_nonempty _).trans ?_
    refine (Finset.expect_le_expect (fun s _ ↦ Finset.single_le_sum
      (f := fun l ↦ (g l s)^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (z s)))).trans ?_
    rw [Finset.expect_sum_comm]
    refine (Finset.sum_le_sum (s := Finset.univ) (fun l _ ↦ ?_)).trans
      (show (∑ _ : L, 3*δ) ≤ (Fintype.card L:ℝ) * (3*δ) by simp)
    simpa only [g,sq_abs] using moment k d (hf' l) h
  have h0 : 0 ≤ 3*δ := le_trans (Finset.expect_nonneg (fun _ _ ↦ sq_nonneg _))
    (moment k d (hf' (z (fun _ ↦ false))) h)
  exact mul_nonneg (by positivity) h0

theorem short_secure (hl : Hard d) (P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
    ∀ i, ∀ (L : Type) [Fintype L], Fintype.card L ≤ J.eval i →
      ∀ (z : Bits (d i) → L)
        (F : L → BatchTranscript (ZMod (modulus i)) (d i) (count i) → ProbComp Bool),
        (∀ l, Mixture (batch (modulus i) (d i) (count i) (width i)) (F l) (P.eval i)) →
        (𝔼 s, |score (Tangent.Twin.fixed (narrow i) (count i) s) (F (z s)) -
          score ($ᵗ (BatchTranscript (ZMod (modulus i)) (d i) (count i))) (F (z s))|) ≤ ε i := by
  choose f hf he using maximum d (P+P+1)
  let δ := fun i ↦ cost d i (f i)
  have h0 (i : ℕ) : 0 ≤ δ i := by
    unfold δ
    rw [cost,advantage_eq_boolDistAdvantage]
    exact abs_nonneg _
  refine ⟨fun i ↦ Real.sqrt (((J.eval i:ℕ):ℝ) * (3 * δ i)),?_,?_⟩
  · apply SearchFiber.decay_of_square _ (fun _ ↦ Real.sqrt_nonneg _)
    have ht :=
      Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle.scaled
        (J*3) (hl (P+P+1) f hf)
    refine negligible_of_le (fun i ↦ ?_) ht
    apply ENNReal.ofReal_le_ofReal
    rw [Real.sq_sqrt (by have := h0 i; positivity),Polynomial.eval_mul,Polynomial.eval_ofNat,
      Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  intro i L hL hJ z F hF
  have hb : Bound i d (P.eval i) (δ i) := by
    intro t ht
    exact he i t (by simpa only [Polynomial.eval_add,Polynomial.eval_one] using ht)
  exact (short_label i d z F hF hb).trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hJ) (by have := h0 i; positivity)))

end FormalProof4FHE.LWE.GSWOneCircular.NativeBlock
