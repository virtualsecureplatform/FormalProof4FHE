import FormalProof4FHE.LWE.GSWOneCircularStableMeansSecurity

/-! # Approximating the first stable block by polynomial circuits -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.FirstStable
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

open RepeatedTests (mean Approx)
open RepeatedTests (every both trial)
open StableMeans (Unchanged Separated perfect)

/-! ## Boolean products and complements with fresh private randomness -/

section

variable {X : Type} {S : Signals X} {a b : ℕ} {D E : X → ProbComp Bool}

def no (D : X → ProbComp Bool) (x : X) : ProbComp Bool :=
  D x >>= fun r ↦ pure (!r)

theorem complement (D : X → ProbComp Bool) (x : X) :
    Sketch.accept (no D x) = 1 - Sketch.accept (D x) := by
  rw [← IntervalCover.Circuit.Gates.Decode.complement]
  unfold Sketch.accept no
  rw [probOutput_bind_eq_sum_fintype]
  simp

theorem flip (h : Mixture S D a) : Mixture S (no D) (a+1) := by
  obtain ⟨I,hI,p,f,hp,ht,hf,he⟩ := h
  refine ⟨I,hI,p,fun i x ↦ !f i x,hp,ht,?_,?_⟩
  · exact fun i ↦ .series (hf i) (.gate rfl rfl (fun u _ ↦ !u))
  intro x
  have ha (b : Bool) : Sketch.accept (pure (!b)) = 1 - Sketch.accept (pure b) := by
    cases b <;> simp [Sketch.accept]
  simp only [complement,he,ha,mul_sub,mul_one,Finset.sum_sub_distrib,ht]

theorem product {I : Type} (T : Finset I) (G : I → X → ProbComp Bool)
    (hg : ∀ i, Mixture S (G i) a) :
    ∃ F, Mixture S F (T.card*(a+1)) ∧
      ∀ x, Sketch.accept (F x) = ∏ i ∈ T, Sketch.accept (G i x) := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun _ ↦ pure true,?_,by simp [Sketch.accept]⟩
    simp only [Finset.card_empty,zero_mul]
    exact ⟨Unit,inferInstance,fun _ ↦ 1,fun _ _ ↦ true,fun _ ↦ zero_le_one,
      by simp,fun _ ↦ .constant _ _,by simp⟩
  | @insert i T hi ih =>
    obtain ⟨F,hF,hv⟩ := ih
    refine ⟨both F (G i),?_,?_⟩
    · rw [Finset.card_insert_of_notMem hi,Nat.succ_mul,← Nat.add_assoc]
      exact RepeatedTests.joint hF (hg i)
    intro x
    rw [RepeatedTests.accept_both,hv,Finset.prod_insert hi,mul_comm]

end

section

variable {I : Type}

theorem square_bound {x y u v : ℝ} (hx : |x| ≤ 1) (hv : |v| ≤ 1) :
    |x*u-y*v| ≤ |x-y|+|u-v| := by
  rw [show x*u-y*v = (x-y)*v + x*(u-v) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hv)
    (mul_le_of_le_one_left (abs_nonneg _) hx)

theorem absolute (S : Finset I) (f : I → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    |∏ i ∈ S, f i| ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ih).trans (hf i)

theorem product_error (S : Finset I) (f g : I → ℝ)
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1)
    {δ : ℝ} (he : ∀ i, |f i - g i| ≤ δ) :
    |(∏ i ∈ S, f i) - (∏ i ∈ S, g i)| ≤ S.card * δ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.card_insert_of_notMem hi,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ δ]
    exact (square_bound (hf i) (absolute S g hg)).trans (add_le_add (he i) ih)

end

/-! ## Polynomial tests for the first stable block -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "O" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

variable (D : ViewObserver k)

variable {n : ℕ} (H : Fin n → Finset (Fin (dimension k)))

local notation "tiny" => (1/2:ℝ)^k

local notation "succeeds" i:arg A:arg y:arg => Unchanged k (H i) D A y
local notation "chance" i:arg A:arg y:arg => mean k (H i) D A y
local notation "earlier" i:arg => Finset.Iio i

def First (i : Fin n) (A : Mask) (y : Y) :=
  succeeds i A y ∧ ∀ j, j < i → ¬ succeeds j A y

noncomputable def selected (i : Fin n) (A : Mask) (y : Y) : ℝ :=
  if First k D H i A y then 1 else 0

theorem formula (i : Fin n) (A : Mask) (y : Y) :
    selected k D H i A y =
      perfect (chance i A y) * ∏ j ∈ earlier i, (1 - perfect (chance j A y)) := by
  unfold selected perfect
  simp only [StableMeans.all_iff]
  split
  · next h =>
    rw [ite_eq_left h.1,one_mul]
    symm
    exact Finset.prod_eq_one fun j hj ↦ by
      rw [ite_eq_right (h.2 j (Finset.mem_Iio.mp hj)),sub_zero]
  next h =>
    by_cases hu : succeeds i A y
    · obtain ⟨j,hj,he⟩ := not_forall.mp (fun hv ↦ h ⟨hu,hv⟩) |>.imp
        (fun j hn ↦ not_imp.mp hn)
      have hz : (∏ l ∈ earlier i, (1 - if succeeds l A y then (1:ℝ) else 0)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_Iio.mpr hj) (by simp [not_not.mp he])
      rw [hz,mul_zero]
    rw [ite_eq_right hu,zero_mul]

def budget (p r : ℕ) := p + r * (p+1+1) + 1

theorem circuit (P : Polynomial ℕ) (hD : Mixture wire D (P.eval k)) (i : Fin n) (t : ℕ) :
    ∃ G : O, Mixture wire G (budget (t*((queryPoly P).eval k+1)) n) ∧
      ∀ A y, response k G A y = chance i A y ^ t *
        ∏ j ∈ earlier i, (1 - chance j A y ^ t) := by
  let U (j : Fin n) := trial k (H j) D t
  have h (j : Fin n) := RepeatedTests.cost k (H j) D P hD t
  obtain ⟨F,hF,he⟩ := product (earlier i) (fun j ↦ no (U j)) (fun j ↦ flip (h j))
  refine ⟨both (U i) F,IntervalCover.Circuit.Gates.Decode.budget
    (RepeatedTests.joint (h i) hF) ?_,?_⟩
  · have hn : (earlier i).card ≤ n := by simp
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _) _
  intro A y
  change Sketch.accept (both (U i) F (save (A,y))) = _
  have hr (j : Fin n) : Sketch.accept (U j (save (A,y))) = chance j A y ^ t :=
    RepeatedTests.at_mask k (H j) D A y t
  simp only [RepeatedTests.accept_both,he,complement,hr]

theorem selector (P : Polynomial ℕ) (hD : Mixture wire D (P.eval k)) (i : Fin n)
    {m : ℕ} (hs : ∀ j A y, Separated m (chance j A y)) :
    ∃ G : O, Mixture wire G (budget (m*k*((queryPoly P).eval k+1)) n) ∧
      ∀ A y, |response k G A y - selected k D H i A y| ≤ (1+n)*tiny := by
  obtain ⟨G,hG,he⟩ := circuit k D H P hD i (m*k)
  refine ⟨G,hG,?_⟩
  intro A y
  let p (j : Fin n) := chance j A y ^ (m*k)
  let v (j : Fin n) := perfect (chance j A y)
  have hp (j : Fin n) : 0 ≤ p j ∧ p j ≤ 1 :=
    ⟨pow_nonneg (RepeatedTests.nonneg k _ D A y) _,
      pow_le_one₀ (RepeatedTests.nonneg k _ D A y) (RepeatedTests.le_one k _ D A y)⟩
  have hv (j : Fin n) : 0 ≤ v j ∧ v j ≤ 1 := by
    unfold v perfect
    split <;> norm_num
  have hh (j : Fin n) : |v j - p j| ≤ tiny :=
    StableMeans.gap (RepeatedTests.nonneg k _ D A y) (RepeatedTests.le_one k _ D A y) (hs j A y) k
  have hu := product_error (earlier i) (fun j ↦ 1 - v j) (fun j ↦ 1 - p j)
    (fun j ↦ by rw [abs_le]; constructor <;> linarith [(hv j).1,(hv j).2])
    (fun j ↦ by rw [abs_le]; constructor <;> linarith [(hp j).1,(hp j).2])
    (δ := tiny) (fun j ↦ by rw [sub_sub_sub_cancel_left,abs_sub_comm]; exact hh j)
  have hq : (earlier i).card ≤ n := by simp
  rw [he,formula,abs_sub_comm,add_mul,one_mul]
  have hi : |v i| ≤ 1 := by rw [abs_of_nonneg (hv i).1]; exact (hv i).2
  have hb (j : Fin n) : |1 - p j| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [(hp j).1,(hp j).2]
  refine (square_bound hi (absolute (earlier i) (fun j ↦ 1 - p j) hb)).trans ?_
  exact add_le_add (hh i) (hu.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) (by positivity)))

end

end FormalProof4FHE.LWE.GSWOneCircular.FirstStable
