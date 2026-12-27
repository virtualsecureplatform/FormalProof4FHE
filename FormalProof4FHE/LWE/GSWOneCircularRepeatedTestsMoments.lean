import FormalProof4FHE.LWE.GSWOneCircularMaskComparisonLists

/-! # Conditional moments on response blocks -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.RepeatedTests
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open PairPacking (Meets)

open NativeHints (response body upperPart record observeBody)
open NativeFixedBody (uniform)
open NativeSketch (centered total deviation)
open NativeTag (OnMasks Local)
open NativeBlock (Price)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (gadgetBlock levelRow)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open LabelledBlock (gap)
open PairCertificates (Fractional tail)
open LocalChanges (Bound)
open PairMass (rounds)
open IntervalBits (band)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshCertificates (same detail)
open RareShift (diff)

open NativeHints (address internal)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (signal_product at_level product)
open NativeSketch (charge residual)
open LabelledBlock (phase translate)


open NativeHints (expose)
open CommonPhase (Signed Term)


open FreshBlockMean (shift)
open StoredAccess (translated)

/-! ## Independent conjunctions and repetitions of randomized tests -/

section

variable {X : Type} {S : Signals X} {a b : ℕ} {D E : X → ProbComp Bool}

def both (D E : X → ProbComp Bool) (x : X) : ProbComp Bool := do
  if ← D x then E x else pure false

theorem accept_both (D E : X → ProbComp Bool) (x : X) :
    Sketch.accept (both D E x) = Sketch.accept (D x) * Sketch.accept (E x) := by
  unfold Sketch.accept both
  rw [probOutput_bind_eq_sum_fintype]
  simp

theorem joint (hD : Mixture S D a) (hE : Mixture S E b) :
    Mixture S (both D E) (a+b+1) := by
  obtain ⟨I,hI,p,f,hp,ht,hf,he⟩ := hD
  obtain ⟨J,hJ,q,g,hq,hu,hg,hw⟩ := hE
  refine ⟨I × J,inferInstance,fun z ↦ p z.1 * q z.2,
    fun z x ↦ f z.1 x && g z.2 x,fun z ↦ mul_nonneg (hp _) (hq _),?_,
    fun z ↦ combine (hf z.1) (hg z.2) (· && ·),?_⟩
  · simp only [Fintype.sum_prod_type,← Finset.mul_sum,hu,mul_one,ht]
  intro x
  rw [accept_both,he,hw,Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [and_eq]; ring

def every (D : X → ProbComp Bool) : ℕ → X → ProbComp Bool
  | 0 => fun _ ↦ pure true
  | t+1 => both (every D t) D

theorem power (D : X → ProbComp Bool) (t : ℕ) (x : X) :
    Sketch.accept (every D t x) = (Sketch.accept (D x))^t := by
  induction t with
  | zero => simp [every,Sketch.accept]
  | succ t ih => rw [every,accept_both,ih,pow_succ]

theorem gates (hD : Mixture S D a) (t : ℕ) : Mixture S (every D t) (t*(a+1)) := by
  induction t with
  | zero =>
    rw [Nat.zero_mul,every]
    exact ⟨Unit,inferInstance,fun _ ↦ 1,fun _ _ ↦ true,fun _ ↦ zero_le_one,
      by simp,fun _ ↦ .constant _ _,by simp⟩
  | succ t ih =>
    rw [every,Nat.succ_mul,← Nat.add_assoc]
    exact joint ih hD

end

/-! ## Testing the conditional acceptance probability on each response block -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "O" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

local notation "Table" => Fin (dimension k) × Fin (dimension k) → ZMod (modulus k)

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

variable (D : ViewObserver k)

variable {I : Type} [Fintype I] (H : I → Finset (Fin (dimension k)))

noncomputable def mean (A : Mask) (y : Y) : ℝ :=
  𝔼 u, response k D A (y + shift k T u)

theorem invariant (A : Mask) (y : Y) (v : Table) :
    mean k T D A (y + shift k T v) = mean k T D A y := by
  exact Fintype.expect_equiv (Equiv.addLeft v) _ _ fun u ↦ by
    simp only [Equiv.coe_addLeft,FreshBlockMean.add,add_assoc]

noncomputable def trial (t : ℕ) : O :=
  every (LabelledBlock.pool k (translated k D) T 0) t

theorem at_mask (A : Mask) (y : Y) (t : ℕ) :
    response k (trial k T D t) A y = mean k T D A y ^ t := by
  let U := LabelledBlock.pool k (translated k D) T 0
  have he : response k (trial k T D t) A y = response k U A y ^ t :=
    power U t (save (A,y))
  rw [he]
  simp only [U,LabelledBlock.at_mask,StoredAccess.response_eq,zero_add,mean]

theorem cost (P : Polynomial ℕ) (h : Mixture wire D (P.eval k)) (t : ℕ) :
    Mixture wire (trial k T D t) (t*((queryPoly P).eval k + 1)) :=
  gates (LabelledBlock.gates k _ T (StoredAccess.gates k D P h) 0) t

theorem few (t : ℕ) : LabelledBlock.Few k T 1 (trial k T D t) := by
  intro b
  refine ⟨Unit,inferInstance,by simp,fun _ ↦ (),?_⟩
  intro s u _ _
  funext A
  simp only [centered,NativeFixedBody.uniform,at_mask,FreshBlockMean.upper,invariant]

theorem nonneg (A : Mask) (y : Y) : 0 ≤ mean k T D A y :=
  Finset.expect_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)

theorem le_one (A : Mask) (y : Y) : mean k T D A y ≤ 1 := by
  apply Finset.expect_le Finset.univ_nonempty
  intro u _
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by rw [ENNReal.ofReal_one]; exact probOutput_le_one)

end

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

local notation "Build" i:arg F:arg p:arg => Mixture (StoredParity.Circuit.wires i) F p

local notation "Sets" i:arg => Finset (Fin (dimension i))

def Moments (i d p t : ℕ) (ε : ℝ) :=
  ∀ (D : ViewObserver i), Build i D p → ∀ T : Sets i,
    d ≤ T.card → ∀ j, j ≤ t → Adv i (trial i T D j) ≤ ε

theorem uniform (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
    ∀ᶠ i in atTop, Moments i (d (atRoot i)) (P.eval i) (J.eval i) (ε i) := by
  obtain ⟨ε,hε,h⟩ := LabelledBlock.bounds d hd hl (J*(queryPoly P + 1)) 1
  refine ⟨ε,hε,?_⟩
  filter_upwards [h] with i hi
  intro D hD T hT j hj
  simp only [Polynomial.eval_one,Polynomial.eval_mul,Polynomial.eval_add] at hi
  obtain ⟨I,hI,p,f,hp,ht,hf,he⟩ := cost i T D P hD j
  refine hi _ (NativeTag.onMasks i _ ?_) T hT (few i T D j)
  exact ⟨I,hI,p,f,hp,ht,fun l ↦ (hf l).budget (Nat.mul_le_mul_right _ hj),he⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.RepeatedTests
