import FormalProof4FHE.LWE.GSWOneCircularFreeSetSupply

/-! # Doubling ordinary binary LWE at an arbitrary outer index -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OuterLWE
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage
open NativeSpread (SmallCost)
open FreeSet (aux)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open NativeLift (work)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open NativeResize (widen)
open NativeShort (project)
open IntervalCover (noise radiusAt)
open FormalProof4FHE.BlockBinary
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open BinaryAux (code Image projected)

/-! ## Conditional bias from a binary LWE game on twice the sample count -/

section

variable {q n m : ℕ} [NeZero q]
local notation "raw" a:arg => batch q n m a
local notation "blockBatch" => BatchTranscript (ZMod q) n m
local notation "blockInput" => BatchTranscript (ZMod q) n (m+m)
local notation "halves" => splitEquiv (ZMod q) n m m
variable (η : ProbComp (ZMod q))

noncomputable def gap (f : blockInput → Bool) :=
  LearningWithErrors.realAdvantage (binary n (m+m) η) (fun X ↦ pure (f X))

def paired (f g : blockBatch → Bool) (X : blockInput) :=
  f (halves X).1 && g (halves X).2

omit [NeZero q] in
theorem compiled {w : ℕ} {f g : blockBatch → Bool} {b : ℕ}
    (hf : Builds (raw w) {f} b) (hg : Builds (raw w) {g} b) :
    Builds (batch q n (m+m) w) {paired f g} (b+b+1) := by
  have hl : Builds (batch q n (m+m) w) (pull (fun X ↦ (halves X).1) (raw w)) 0 := by
    apply Builds.wires
    rintro _ ⟨_,⟨⟨i,j,d⟩,rfl⟩,rfl⟩
    exact ⟨(i,Fin.castAdd m j,d),by cases i <;> rfl⟩
  have hr : Builds (batch q n (m+m) w) (pull (fun X ↦ (halves X).2) (raw w)) 0 := by
    apply Builds.wires
    rintro _ ⟨_,⟨⟨i,j,d⟩,rfl⟩,rfl⟩
    exact ⟨(i,Fin.natAdd m j,d),by cases i <;> rfl⟩
  have ha := hl.series (hf.subst (fun X ↦ (halves X).1))
  have hb := hr.series (hg.subst (fun X ↦ (halves X).2))
  simp only [pull,Set.image_singleton,zero_add] at ha hb
  exact combine ha hb (· && ·)

def testBit (f : blockBatch → Bool) := fun X ↦ (pure (f X) : ProbComp Bool)

noncomputable def fixedRate (f : blockBatch → Bool) (s : Bits n) :=
  Extrapolate.score (Tangent.Twin.fixed η m s) (testBit f)

noncomputable def uniformRate (f : blockBatch → Bool) :=
  Extrapolate.score ($ᵗ blockBatch) (testBit f)

theorem cross_cost (f g : blockBatch → Bool) :
    |(𝔼 s, fixedRate η f s * fixedRate η g s) - uniformRate f * uniformRate g| =
      gap η (paired f g) := by
  have he : Tangent.Twin.run (both (testBit f) (testBit g)) =
      fun X ↦ (pure (paired f g X) : ProbComp Bool) := by
    funext X
    simp only [Tangent.Twin.run,Function.uncurry,both,Tangent.gate,testBit,paired]
    cases f (halves X).1 <;> simp
  have hh := cross η (testBit f) (testBit g)
  rw [he] at hh
  rw [gap,advantage_eq_boolDistAdvantage]
  exact congrArg (fun x : ℝ ↦ |x|) hh.symm

def Bound (w b : ℕ) (δ : ℝ) :=
  ∀ t : blockInput → Bool, Builds (batch q n (m+m) w) {t} (b+b+1) → gap η t ≤ δ

theorem unitScore (P : ProbComp (blockBatch)) :
    Extrapolate.score P (testBit (fun _ ↦ true)) = 1 := by
  rw [Extrapolate.score,PartialSearch.event]
  simp [testBit,expectation_const]

theorem moment {w : ℕ} {f : blockBatch → Bool} {b : ℕ} (hf : Builds (raw w) {f} b)
    {δ : ℝ} (hb : Bound (n := n) (m := m) η w b δ) :
    (𝔼 s, (fixedRate η f s - uniformRate f)^2) ≤ 3*δ := by
  have h₁ := hb _ (compiled hf ((Builds.constant (raw w) true).budget (Nat.zero_le b)))
  have h₂ := hb _ (compiled hf hf)
  rw [← cross_cost η] at h₁ h₂
  have ht (s : Bits n) : fixedRate (m := m) η (fun _ ↦ true) s = 1 := unitScore _
  have hu : uniformRate (n := n) (m := m) (q := q) (fun _ ↦ true) = 1 := unitScore _
  simp only [ht,hu,mul_one] at h₁
  have ha : uniformRate f ≤ 1 := by
    simpa only [uniformRate,Extrapolate.score,ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top
        (show Pr[= true | ($ᵗ blockBatch) >>= testBit f] ≤ 1 from probOutput_le_one)
  have hn : 0 ≤ uniformRate f := ENNReal.toReal_nonneg
  have hx := mul_le_mul_of_nonneg_right (abs_le.mp h₁).1 hn
  have hy := mul_le_mul_of_nonneg_left ha ((abs_nonneg _).trans h₁)
  simp only [sub_sq]
  simp only [Finset.expect_add_distrib,Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty,← Finset.expect_mul,← Finset.mul_expect,sq]
  linarith only [le_of_abs_le h₂,hx,hy]

theorem conditional {w b : ℕ} {δ : ℝ} (hb : Bound (n := n) (m := m) η w b δ) :
    SmallCost q n m w b η (Real.sqrt (3*δ)) := by
  intro f hf
  apply Real.le_sqrt_of_sq_le
  refine (HelperEntropy.square_mean Finset.univ_nonempty _).trans ?_
  simp only [NativeSpread.cost_binary,sq_abs]
  exact moment η hf hb

end

/-! ## Ordinary binary LWE indexed by the size of the stored key experiment -/

section

variable (J D : ℕ → ℕ)

abbrev Trial (k : ℕ) := BatchTranscript (ZMod (modulus (J k))) (D k) (count k + count k)

def wiresAt (k : ℕ) : Signals (Trial J D k) :=
  batch (modulus (J k)) (D k) (count k + count k) (width (J k))

/-- All circuit sizes and negligible functions use the outer parameter k.
The input has ordinary binary-secret LWE samples or independent uniform
entries. Neither experiment has auxiliary data about the secret. -/
def Secure : Prop :=
  ∀ (P : Polynomial ℕ) (f : ∀ k, Trial J D k → Bool),
    (∀ k, Builds (wiresAt J D k) {f k} (P.eval k)) →
    negligible (fun k ↦ ENNReal.ofReal (gap (narrow (J k)) (f k)))

theorem same (D : ℕ → ℕ) : Secure id D ↔ Hard D := Iff.rfl

theorem maximum (P : Polynomial ℕ) (k : ℕ) :
    ∃ f : Trial J D k → Bool, Builds (wiresAt J D k) {f} (P.eval k) ∧
      ∀ t : Trial J D k → Bool, Builds (wiresAt J D k) {t} (P.eval k) →
        gap (narrow (J k)) t ≤ gap (narrow (J k)) f := by
  classical
  let A := Finset.univ.filter (fun f : Trial J D k → Bool ↦ Builds (wiresAt J D k) {f} (P.eval k))
  have hn : A.Nonempty := ⟨fun _ ↦ false, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,.budget (.constant _ _) (Nat.zero_le _)⟩⟩
  obtain ⟨f,hf,hh⟩ := Finset.exists_max_image A (gap (narrow (J k))) hn
  exact ⟨f,(Finset.mem_filter.mp hf).2,fun t ht ↦ hh t
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩)⟩

theorem uniform_cost (hl : Secure J D) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, (∀ i, 0 ≤ δ i) ∧ negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i, SmallCost (modulus (J i)) (D i) (count i) (width (J i))
        (P.eval i) (narrow (J i)) (δ i) := by
  choose f hf he using maximum J D (P+P+1)
  let e := fun i ↦ gap (narrow (J i)) (f i)
  have h0 (i : ℕ) : 0 ≤ e i := by
    unfold e
    rw [gap,advantage_eq_boolDistAdvantage]
    exact abs_nonneg _
  refine ⟨fun i ↦ Real.sqrt (3*e i),fun _ ↦ Real.sqrt_nonneg _,?_,?_⟩
  · apply SearchFiber.decay_of_square _ (fun _ ↦ Real.sqrt_nonneg _)
    have ht := scaled 3 (hl (P+P+1) f hf)
    refine negligible_of_le (fun i ↦ ?_) ht
    apply ENNReal.ofReal_le_ofReal
    rw [Real.sq_sqrt (by have := h0 i; positivity),Polynomial.eval_ofNat,Nat.cast_ofNat]
  intro i
  exact conditional _ fun t ht ↦ he i t (by
    simpa only [Polynomial.eval_add,Polynomial.eval_one] using! ht)

end

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "W" => width k

theorem cost_bound (P : Polynomial ℕ) {j d : ℕ} (hj : j ≤ k) (hd : d ≤ N) :
    work N d M (width j) W (P.eval k) ≤ (HelperEntropy.work P).eval k := by
  rw [HelperEntropy.work_eval]
  have hw : width j ≤ W := Nat.pow_le_pow_left (Nat.succ_le_succ hj) _
  have hp : 0 < M := Fin.pos (publicColumn (native k) (n := N) (NativePublic.first k))
  have hr : Affine.Lossy.Gates.rowCost d (width j) ≤
      (M+M)*(Affine.Lossy.Gates.rowCost N W + adder W) := by
    refine le_trans ?_ ((Nat.le_add_right _ (adder W)).trans (Nat.le_mul_of_pos_left _ (by omega)))
    unfold Affine.Lossy.Gates.rowCost Affine.Lossy.Gates.dotCost adder
    gcongr
  dsimp only [work,HelperEntropy.totalCost,Affine.Lossy.Gates.dotCost]
  have ha : adder (width j) ≤ adder W := by unfold adder; gcongr
  gcongr

theorem fits : aux k ≤ N := by
  have hr : FreeSet.rounds k ≤ k+1 := (Nat.log_le_self _ _).trans (Nat.log_le_self _ _)
  have hw : width (FreeSet.index k) ≤ W :=
    Nat.pow_le_pow_left (Nat.succ_le_succ (FreeSet.below_outer k)) _
  rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq,FreeSet.aux]
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hr) hw).trans ?_
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (by
    change (k+1)*(k+1)^2 ≤ (k+1)^5
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by decide))

end

end FormalProof4FHE.LWE.GSWOneCircular.OuterLWE
