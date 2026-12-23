import FormalProof4FHE.LWE.GSWOneCircularWeightedHighRow
import FormalProof4FHE.LWE.GSWOneCircularMaskCellArithmetic
import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverCircuit

/-! # Boolean circuit size of the full-dimensional hidden-row reduction -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask.Extract.HighRow.Gates
open Recycle Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open GSWSelfKey GSWSampling GSWStoredSecurityView GSWMixedStoredView GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

section Generic
variable {q n w : ℕ} [NeZero q] (hq : q = 2^w)
local notation "R" => Nat.choose n 2
local notation "Raw" => BatchTranscript (ZMod q) n (n.choose 2)
local notation "Src" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.batch q n R w

def rotationCost (w r : ℕ) := r * (adder w + scaleCost w + adder w)

def rotate (U : MixedBasis.Basis q n) (z : Vec q R) (x : Raw) :=
  MixedBasis.rotate U (x.1, x.2 + z)

include hq in
theorem rotation (U : MixedBasis.Basis q n) (z : Vec q R) :
    BatchSize Src w (rotate U z) (rotationCost w R) := by
  have h := input (q := q) (n := n) (m := R) (w := w)
  constructor
  · intro i j
    have he (l : Triangle.Index n) : Has Src w (fun x ↦ x.1 i l * U.val l j)
        (adder w + scaleCost w) := by
      simp only [mul_comm _ (U.val l j)]
      exact (times hq (h.mask i l) _).budget (by unfold scaleCost; omega)
    simpa only [Finset.card_univ, Triangle.Index, Fintype.card_fin] using!
      sum hq _ he Finset.univ
  · intro j
    have he (l : Triangle.Index n) : Has Src w (fun x ↦ (x.2 l + z l) * U.val l j)
        (adder w + scaleCost w) := by
      simp only [mul_comm _ (U.val l j)]
      exact (times hq (plus hq (h.body l) (constant _)) _).budget (by unfold scaleCost; omega)
    simpa only [Finset.card_univ, Triangle.Index, Fintype.card_fin] using!
      sum hq _ he Finset.univ

variable (a : ℕ) (g : GSWGadget.Parameters q) (p : ℕ)
local notation "M" => errorCount g n p
local notation "C" => Product.compiler g p a Triangle.read

include hq in
theorem terms {b : ℕ} {F : Raw → Raw} (hf : BatchSize Src w F b) (j : Fin M) :
    TermSize Src w (Prefix.splitAt (le_refl n)) (fun x ↦ Product.term g p a Triangle.read (F x) j)
      (b + scaleCost w + scaleCost w) := by
  let e := Prefix.splitAt (le_refl n)
  have read (i l : Fin n) : TermSize Src w e (fun x ↦ Triangle.read (F x) i l)
      (b + scaleCost w) := by
    by_cases il : i ≠ l
    · simp only [Triangle.read, dite_eq_left il]
      exact ⟨fun t ↦ negate hq (hf.mask t _), (hf.body _).budget (Nat.le_add_right _ _)⟩
    simp only [Triangle.read, dite_eq_right il]
    exact empty_term e
  refine Fin.addCases (m := p) (n := columns g n) (fun l ↦ ?_) (fun l ↦ ?_) j
  · simp only [Product.term, Fin.addCases_left]
    exact empty_term e
  simp only [Product.term, Fin.addCases_right, Product.control]
  cases (fullLayout g n).coordinate l with
  | none => exact empty_term e
  | some i =>
    by_cases hi : i = encryptedIndex g l
    · simp only [hi,ite_true]
      exact empty_term e
    simp only [hi,ite_false]
    exact amplify hq e a (read _ _) _

def transform (U : MixedBasis.Basis q n) (z : Vec q R) (t : Coins R M) (e : Vec q M)
    (x : Raw) : BatchTranscript (ZMod q) n M :=
  let Y := rotate U z x
  let Z := (GSWTranscriptCompiler.simulate C (Y, recycle Y t)).2
  (Z.1, Z.2 + e)

def work (w r : ℕ) := costPerWord w r (rotationCost w r) + adder w

include hq in
theorem transform_size (U : MixedBasis.Basis q n) (z : Vec q R) (t : Coins R M) (e : Vec q M) :
    BatchSize Src w (transform a g p U z t e) (work w R) := by
  have hf := rotation hq U z
  have hr := recycled hq hf t
  have ht := terms hq a g p hf
  constructor
  · intro i j
    have h := plus hq (constant (Layout.affine g n p i j)) ((ht j).1 i)
    simp only [transform, GSWTranscriptCompiler.simulate, Product.compiler,
      Matrix.add_apply, sub_eq_add_neg]
    exact (plus hq (hr.mask i j) (negate hq h)).budget (by
      unfold work costPerWord; omega)
  · intro j
    simp only [transform, GSWTranscriptCompiler.simulate, Product.compiler, Pi.add_apply]
    exact (plus hq (plus hq (hr.body j) (ht j).2) (constant (e j))).budget (by
      unfold work costPerWord; omega)

variable (D : Observer g n p) (U : MixedBasis.Basis q n)

def gateCount (n m r w b : ℕ) := (n+1)*m*w*work w r + b

include hq in
theorem fixed (offset : Vec q R) (radius rounds : ℕ) {b : ℕ} (hd : Mixture (stored g p n w) D b) :
    Mixture Src (fun x ↦ MixedBasis.test U a g p radius rounds D (x.1, x.2 + offset))
      (gateCount n M R w b) := by
  let coins : ProbComp (Coins R M × Vec q M) := do
    let t ← $ᵗ Coins R M
    let e ← ProbComp.sampleIID M (UniformInterval.sample q radius rounds)
    return (t,e)
  let prep := fun (s : Coins R M × Vec q M) (x : Raw) ↦
    storeTranscript g (transform a g p (U⁻¹) offset s.1 s.2 x)
  have hp (s) : Builds Src (pull (prep s) (stored g p n w)) ((n+1)*M*w*work w R) := by
    unfold prep stored pull
    unfold Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.batch
    rw [Set.image_image, ← Set.range_comp]
    simp only [Function.comp_def, readView_storeTranscript]
    have hb := bundle (transform_size hq a g p (U⁻¹) offset s.1 s.2)
    unfold pull Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.batch at hb
    rw [← Set.range_comp] at hb
    exact hb
  have h := IntervalCover.Circuit.randomized coins prep D hp hd
  simpa only [gateCount, coins, prep, transform, rotate, bind_assoc, pure_bind, MixedBasis.test,
    MixedBasis.prepare, generate, assemble, NoiseFlooding.flood, liftObserver] using h

end Generic

open Extrapolate GSWQuadraticPreimage
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (batch)

theorem pick {X I : Type} [Fintype I] [SampleableType I]
    (S U : ProbComp X) (T : I → X → ProbComp Bool) :
    ∃ i, |delta S U (Color.mix T)| ≤ |delta S U (T i)| := by
  obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ
    (fun j ↦ |delta S U (T j)|) Finset.univ_nonempty
  rw [Color.mix_delta]
  exact ⟨i,(Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty h)⟩

theorem extend {q n m w b : ℕ} [NeZero q] (r : ℕ) (χ : ProbComp (ZMod q))
    (f : BatchTranscript (ZMod q) n m → Bool)
    (hf : Builds (batch q n m w) {f} b) :
    ∃ g, Builds (batch q n (m+r) w) {g} b ∧
      LearningWithErrors.realAdvantage (binary n m χ) (fun x ↦ pure (f x)) =
      LearningWithErrors.realAdvantage (binary n (m+r) χ) (fun x ↦ pure (g x)) := by
  let fst := fun x ↦ (splitEquiv (ZMod q) n m r x).1
  refine ⟨f ∘ fst,?_,?_⟩
  · have hw : pull fst (batch q n m w) ⊆ batch q n (m+r) w := by
      rintro _ ⟨_,⟨⟨i,j,t⟩,rfl⟩,rfl⟩
      refine ⟨(i,Fin.castAdd r j,t),?_⟩
      cases i <;> rfl
    have hs := hf.subst fst
    rw [show pull fst {f} = {f ∘ fst} from Set.image_singleton] at hs
    simpa only [zero_add] using Builds.series (.wires hw) hs
  · rw [advantage_eq_boolDistAdvantage, advantage_eq_boolDistAdvantage]
    exact congrArg abs (Tangent.Joint.left (n := r) χ (fun x ↦ pure (f x))).symm

variable (O : ∀ k, ViewObserver k) (k : ℕ)
local notation "D" => dimension k
local notation "Q" => modulus k
local notation "R" => Nat.choose (dimension k) 2
local notation "M" => count k
local notation "W" => width k
local notation "Src" => batch Q D R W
local notation "HMat" => Matrix (Fin (size k)) (Triangle.Index D) (ZMod Q)
local notation "Raw" => BatchTranscript (ZMod Q) D R

noncomputable def branchTest (i : Fin (size k)) (H : HMat) (B : Coeff k) (x : Raw) :=
  FreeMask.check k O B (x.1, x.2 + (2:ZMod Q)^cutoff k • H.row i)

theorem reduce (i : Fin (size k)) {b : ℕ}
    (hd : Mixture (stored (native k) (publicSamples k) D W) (O k) b) :
    ∃ f, Builds Src {f} (gateCount D M R W b) ∧
      fullCost O k i ≤ LearningWithErrors.realAdvantage (binary D R (narrow k)) (fun x ↦ pure (f x)) := by
  let L := binary D R (narrow k)
  let S := LearningWithErrors.distr L
  let U := LearningWithErrors.uniformDistr L
  have eq : HighRow.reduction (derived k O) i (cutoff k) =
      Color.mix (fun H ↦ Color.mix (branchTest O k i H)) := by
    funext x
    simp only [HighRow.reduction, derived, splitRaw, Equiv.coe_fn_mk,
      Equiv.apply_symm_apply, Recycle.batch, Color.mix, branchTest]
  obtain ⟨H,hh⟩ := pick S U (fun H ↦ Color.mix (branchTest O k i H))
  obtain ⟨B,hb⟩ := pick S U (branchTest O k i H)
  have he : fullCost O k i ≤ |delta S U (branchTest O k i H B)| := by
    rw [fullCost, eq, advantage_eq_boolDistAdvantage]
    exact hh.trans hb
  by_cases h : IsUnit B
  · have hm : Mixture Src (branchTest O k i H B) (gateCount D M R W b) := by
      unfold branchTest FreeMask.check
      simp only [dite_eq_left h]
      exact fixed (by unfold modulus width; rfl) _ _ _ _ _ _ _ _ hd
    obtain ⟨f,hf,hc⟩ := fix _ hm S U
    refine ⟨f,hf,?_⟩
    rw [advantage_eq_boolDistAdvantage]
    exact he.trans hc
  · refine ⟨fun _ ↦ false, (Builds.constant _ _).budget (Nat.zero_le _),?_⟩
    rw [advantage_eq_boolDistAdvantage]
    unfold branchTest FreeMask.check at he
    simp only [dite_eq_right h] at he
    exact he

open Tangent.Clique.Direct
open IntervalCover.Circuit (HardAt zeroBudget zeroBudget_eval)

noncomputable def polynomial (P : Polynomial ℕ) :=
  let n := Flip.Original.size
  let r := n^2
  let w := (Polynomial.X + 1 : Polynomial ℕ)^2
  let c := w * (4*w + 2)
  let s := w * (2*c)
  let a := r * (c+s+c)
  (n+1)*rowPolynomial*w*(r*(a+c) + (a+s+s+s) + c + c) + P

theorem gate_bound (P : Polynomial ℕ) :
    gateCount D M R W (P.eval k) ≤ (polynomial P).eval k := by
  have hs : R ≤ D ^ 2 := by
    rw [Nat.choose_two_right, sq]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hm : gateCount D M R W (P.eval k) ≤ gateCount D M (D^2) W (P.eval k) := by
    unfold gateCount work costPerWord rotationCost
    gcongr
  refine hm.trans_eq ?_
  simp only [polynomial, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X, Flip.Original.size_eq,
    rowPolynomial_eval]
  rfl

variable {P : Polynomial ℕ}

theorem zero (hl : HardAt samples) (hd : Small O P) :
    negligible (fun k ↦ ENNReal.ofReal (zeroCost O k)) := by
  have ht (j : ℕ) : ∃ f, Builds (IntervalCover.Circuit.sources samples j) {f}
      ((zeroBudget P).eval j) ∧ zeroCost O j ≤ IntervalCover.Circuit.expense samples j f := by
    rw [zeroBudget_eval]
    exact IntervalCover.Circuit.fixed_test (native j) (publicSamples j) (samples j) (O j)
      (fresh j) (narrow j) (by unfold modulus width; rfl) (hd j)
  choose f hf hb using ht
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (hb j)) (hl (zeroBudget P) f hf)

theorem full (hl : HardAt samples) (hd : Small O P) (i : ∀ k, Fin (size k)) :
    negligible (fun k ↦ ENNReal.ofReal (fullCost O k (i k))) := by
  have ht (j : ℕ) : ∃ f, Builds (IntervalCover.Circuit.sources samples j) {f}
      ((polynomial P).eval j) ∧ fullCost O j (i j) ≤ IntervalCover.Circuit.expense samples j f := by
    obtain ⟨g,hg,hb⟩ := reduce O j (i j) (hd j)
    obtain ⟨f,hf,he⟩ := extend (count j) (narrow j) g hg
    exact ⟨f,hf.budget (gate_bound j P),hb.trans_eq he⟩
  choose f hf hb using ht
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (hb j)) (hl (polynomial P) f hf)

end FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask.Extract.HighRow.Gates
