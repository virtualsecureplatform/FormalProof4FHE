import FormalProof4FHE.LWE.GSWOneCircularAnchoredHintDistribution

/-! # Changing one of two ordinary batches before the observation -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.AnchoredHint
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)
open PrecisionGates (twoWidths twoWidths_fits)
open AlternatingHint (hint answer)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Bridge (prefix_law firstCols)
open GSWQuadraticPreimage (splitEquiv)

/-! ## A joint observation of two ordinary batches at a fixed key -/

section

variable {p d n m w : ℕ} [NeZero p]
local notation "P" => ZMod p
local notation "Part" => BatchTranscript (ZMod p) d n
local notation "Whole" => BatchTranscript (ZMod p) d m
local notation "Funs" => BatchTranscript (ZMod p) d n → BatchTranscript (ZMod p) d n → ProbComp Bool
local notation "half" => splitEquiv (ZMod p) d n n
local notation "fix" χ:arg t:arg s:arg => Tangent.Twin.fixed χ t s
local notation "unif" t:arg => ($ᵗ BatchTranscript (ZMod p) d t)

def restrictTo (h : n+n ≤ m) (F : Funs) (Y : Whole) :=
  Tangent.Twin.run F (firstCols h Y)

theorem pair (χ : ProbComp P) (s : Bits d) (F : Funs) :
    evalDist (fix χ (n+n) s >>= Tangent.Twin.run F) =
      evalDist (do
        let x ← fix χ n s
        let y ← fix χ n s
        F x y) := by
  have hs := SharedRandomness.evalDist_bind_eq_of_evalDist_eq
    (TwoBlock.split_real_evalDist d n n (pure s) binaryEmbed χ)
    (fun x ↦ Function.uncurry F (TwoBlock.toTranscriptPair x))
  simp only [LearningWithErrors.distr,embeddedBatchProblem,TwoBlock.problem,
    TwoBlock.heterogeneousProblem,bind_assoc,LawfulMonad.pure_bind] at hs
  simp only [Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind]
  refine hs.trans ?_
  rw [evalDist_bind,← FiniteProduct.evalDist_independent_uniform_product,← evalDist_bind]
  simp only [bind_assoc,LawfulMonad.pure_bind]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  rw [evalDist_bind_bind_swap]
  rfl

theorem real (h : n+n ≤ m) (χ : ProbComp P) (s : Bits d) (F : Funs) :
    score (fix χ m s) (restrictTo h F) =
      expectation (fix χ n s) fun x ↦ score (fix χ n s) (F x) := by
  unfold score restrictTo
  rw [probOutput_congr rfl (prefix_law χ s h _),probOutput_congr rfl (pair χ s F)]
  exact PartialSearch.event _ _

theorem prefix_average (h : n ≤ m) (F : Part → ℝ) :
    (𝔼 A : Whole, F (firstCols h A)) = 𝔼 X, F X := by
  let f : Fin n → Fin m := Fin.castLE h
  let g (X : Part) : Whole :=
    (of fun i ↦ Function.extend f (X.1 i) 0,Function.extend f X.2 0)
  apply translated_mean (firstCols h) g _ F
  intro X Y
  have hi : Function.Injective f := Fin.castLE_injective h
  apply Prod.ext
  · ext i j
    change X.1 i (f j) + Function.extend f (Y.1 i) 0 (f j) = X.1 i (f j) + Y.1 i j
    rw [hi.extend_apply]
  funext j
  change X.2 (f j) + Function.extend f Y.2 0 (f j) = X.2 (f j) + Y.2 j
  rw [hi.extend_apply]

theorem random (h : n+n ≤ m) (F : Funs) :
    score (unif m) (restrictTo h F) = 𝔼 x, score (unif n) (F x) := by
  simp only [score,restrictTo,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  rw [prefix_average h (fun X ↦ Pr[= true | Tangent.Twin.run F X].toReal)]
  have he := Fintype.expect_equiv half (fun X ↦ Pr[= true | Tangent.Twin.run F X].toReal)
    (fun z ↦ Pr[= true | F z.1 z.2].toReal) (fun _ ↦ rfl)
  exact he.trans (NativePad.avg_prod _)

end

/-! ## Replacing just one batch with the other still present -/

section

variable {p d n m w : ℕ} [NeZero p]
local notation "P" => ZMod p
local notation "Part" => BatchTranscript (ZMod p) d n
local notation "Whole" => BatchTranscript (ZMod p) d m
local notation "Funs" => BatchTranscript (ZMod p) d n → BatchTranscript (ZMod p) d n → ProbComp Bool
local notation "fix" χ:arg t:arg s:arg => Tangent.Twin.fixed χ t s
local notation "unif" t:arg => ($ᵗ BatchTranscript (ZMod p) d t)
local notation "bits" => batch p d m w

noncomputable def same (χ : ProbComp P) (s : Bits d) (F : Funs) :=
  expectation (fix χ n s) fun y ↦ score (fix χ n s) (F y)

noncomputable def mixed (χ : ProbComp P) (s : Bits d) (F : Funs) :=
  expectation (fix χ n s) fun y ↦ score (unif n) (F y)

noncomputable def independent (F : Funs) := 𝔼 y, score (unif n) (F y)

def feed (F : Funs) (x : Part) := fun y (_ : Part) ↦ F y x

theorem mixed_mean (χ : ProbComp P) (s : Bits d) (F : Funs) :
    mixed χ s F = 𝔼 x, same χ s (feed F x) := by
  simp only [mixed,same,feed,score,PartialSearch.event,expectation_const,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  exact HelperEntropy.exchange _ _

theorem independent_mean (F : Funs) :
    independent F = 𝔼 x, independent (feed F x) := by
  simp only [independent,feed,score,PartialSearch.event,expectation_const,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  exact Finset.expect_comm _ _ _

variable {L : Type} (z : Bits d → L)
    (F : L → BatchTranscript (ZMod p) d n → BatchTranscript (ZMod p) d n → ProbComp Bool)

theorem difference (χ : ProbComp P) {ε : ℝ}
    (hr : (𝔼 s, |same χ s (F (z s)) - independent (F (z s))|) ≤ ε)
    (hg : ∀ x, (𝔼 s,
      |same χ s (feed (F (z s)) x) - independent (feed (F (z s)) x)|) ≤ ε) :
    (𝔼 s, |same χ s (F (z s)) - mixed χ s (F (z s))|) ≤ ε + ε := by
  refine (Finset.expect_le_expect fun s _ ↦
    abs_sub_le _ (independent (F (z s))) _).trans ?_
  rw [Finset.expect_add_distrib]
  refine add_le_add hr ?_
  simp_rw [abs_sub_comm (independent _),mixed_mean]
  conv_lhs =>
    arg 2
    ext s
    rw [independent_mean (F (z s)),← Finset.expect_sub_distrib]
  refine (Finset.expect_le_expect fun s _ ↦ Finset.abs_expect_le _ _).trans ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun x _ ↦ hg x

theorem sufficient (χ : ProbComp P) (h : n+n ≤ m) {ε : ℝ} {r : ℕ}
    (he : ∀ G : L → (Whole) → ProbComp Bool, (∀ l, Mixture bits (G l) r) →
      (𝔼 s, |score (fix χ m s) (G (z s)) - score (unif m) (G (z s))|) ≤ ε)
    (hr : ∀ l, Mixture bits (restrictTo h (F l)) r)
    (hu : ∀ x l, Mixture bits (restrictTo h (feed (F l) x)) r) :
    (𝔼 s, |same χ s (F (z s)) - mixed χ s (F (z s))|) ≤ ε + ε := by
  apply difference z F χ
  · simpa only [real,random,same,independent] using he _ hr
  intro x
  simpa only [real,random,same,independent] using he _ (hu x)

end

/-! ## Circuit size for reading the two prepared inputs -/

section

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

section

variable {p d n m w : ℕ} [NeZero p]
local notation "P" => ZMod p
local notation "Part" => BatchTranscript (ZMod p) d n
local notation "Whole" => BatchTranscript (ZMod p) d m
local notation "Funs" => BatchTranscript (ZMod p) d n → BatchTranscript (ZMod p) d n → ProbComp Bool
local notation "fix" χ:arg t:arg s:arg => Tangent.Twin.fixed χ t s
local notation "unif" t:arg => ($ᵗ BatchTranscript (ZMod p) d t)
local notation "bits" => batch p d m w
local notation "Vec" => Matrix (Fin d) (Fin n) (ZMod p)
local notation "aVec" => Fin n → ZMod p
local notation "read" => NativeCoupled.joint (batch p (d+1) n w)
local notation "Test" => BatchTranscript (ZMod p) (d+1) n ×
  BatchTranscript (ZMod p) (d+1) n → ProbComp Bool
local notation "step" => scaleCost w + adder w
local notation "gates" => ((d+1)+1)*n*w*(scaleCost w + adder w)

variable {X : Type} {S : Signals X}

omit [NeZero p] in
theorem first (hq : p = 2^w) {Y : X → Part} (hy : BatchSize S w Y 0)
    (a : aVec) :
    BatchSize S w (fun x ↦ extend a (Y x)) step := by
  constructor
  · intro i c
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact (constant (a c)).budget (Nat.zero_le _)
    change Has S w (fun x ↦ headRow a (Y x).1 c j.succ) step
    simp only [headRow,Fin.cons_succ]
    exact (hy.mask j c).budget (Nat.zero_le _)
  intro c
  exact (plus hq (constant (a c)) (hy.body c)).budget (by omega)

theorem second (hq : p = 2^w) {Y : X → Part} (hy : BatchSize S w Y 0)
    (G : Vec) :
    BatchSize S w (fun x ↦ conceal G (Y x)) step := by
  constructor
  · intro i c
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact (hy.body c).budget (Nat.zero_le _)
    change Has S w (fun x ↦ headRow (Y x).2 (-(Y x).1 + G) c j.succ) step
    simp only [headRow,Fin.cons_succ,Matrix.add_apply,Matrix.neg_apply]
    exact (plus hq (negate hq (hy.mask j c)) (constant (G j c))).budget (by omega)
  intro c
  exact (constant 0).budget (Nat.zero_le _)

def observer (a : aVec) (G : Vec) (D : Test) : Funs :=
  fun y x ↦ D (extend a x,conceal G y)

theorem observe_both (hq : p = 2^w) {Y Z : X → Part} (hy : BatchSize S w Y 0)
    (hz : BatchSize S w Z 0) (a : aVec) (G : Vec) {D : Test} {r : ℕ}
    (hd : Mixture read D r) :
    Mixture S (fun x ↦ observer a G D (Y x) (Z x)) ((gates)+(gates)+r) :=
  NativeCoupled.compose _ (NativeCoupled.pair _ _
    (bundle (first hq hz a)) (bundle (second hq hy G))) hd

omit [NeZero p] in
theorem select (j : Fin n → Fin m) :
    BatchSize bits w (fun x : Whole ↦
      ((of fun i c ↦ x.1 i (j c)),fun c ↦ x.2 (j c))) 0 := by
  constructor
  · exact fun i c ↦ input.mask i (j c)
  exact fun c ↦ input.body (j c)

omit [NeZero p] in
theorem const_size (Z : Part) : BatchSize S w (fun _ ↦ Z) 0 :=
  ⟨fun _ _ ↦ constant _,fun _ ↦ constant _⟩

theorem built (hq : p = 2^w) (h : n+n ≤ m) (a : aVec) (G : Vec) {D : Test} {r : ℕ}
    (hd : Mixture read D r) :
    Mixture bits (restrictTo h (observer a G D)) ((gates)+(gates)+r) :=
  observe_both hq (select (fun c ↦ Fin.castLE h (Fin.castAdd n c)))
    (select (fun c ↦ Fin.castLE h (Fin.natAdd n c))) a G hd

theorem fed (hq : p = 2^w) (h : n+n ≤ m) (a : aVec) (G : Vec) {D : Test} {r : ℕ}
    (hd : Mixture read D r) (x : Part) :
    Mixture bits (restrictTo h (feed (observer a G D) x)) ((gates)+(gates)+r) :=
  observe_both hq (select (fun c ↦ Fin.castLE h (Fin.castAdd n c)))
    (const_size x) a G hd

def cost (d n w r : ℕ) : ℕ :=
  let c := ((d+1)+1)*n*w*(scaleCost w + adder w)
  c + c + r

theorem bound (χ : ProbComp P) (hq : p = 2^w) (h : n+n ≤ m)
    {L : Type} (z : Bits d → L) (D : L → (Test)) {ε : ℝ} {r : ℕ}
    (hd : ∀ l, Mixture read (D l) r)
    (he : ∀ K : L → Whole → ProbComp Bool, (∀ l, Mixture bits (K l) (cost d n w r)) →
      (𝔼 s, |score (fix χ m s) (K (z s)) - score (unif m) (K (z s))|) ≤ ε)
    (a : aVec) (G : Vec) :
    (𝔼 s, |same χ s (observer a G (D (z s))) -
      mixed χ s (observer a G (D (z s)))|) ≤ ε + ε :=
  sufficient z (fun l ↦ observer a G (D l)) χ h he
    (fun l ↦ built hq h a G (hd l)) (fun x l ↦ fed hq h a G (hd l) x)

end

end

end FormalProof4FHE.LWE.GSWOneCircular.AnchoredHint
