import FormalProof4FHE.LWE.GSWOneCircularStableMeansStability

/-! # Security from a fixed count without block flags -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.StableMeans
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

section

variable (k : ℕ)
local notation "wire" => StoredParity.Circuit.wires k
local notation "SetK" => Finset (Fin (dimension k))

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

variable (D : ViewObserver k)

variable {I : Type} [Fintype I] (H : I → Finset (Fin (dimension k)))

local notation "tiny" => (1/2:ℝ)^k

theorem approximate {d p m q r : ℕ} (hd : ∀ i, d ≤ (H i).card)
    (hr : Fintype.card I ≤ r) (hm : 1 ≤ m) (hq : 1 ≤ q)
    (hD : Mixture wire D p) (h : Stable k D H m q) :
    Approx k D d p (m*k) r (r * tiny) := by
  refine ⟨I,inferInstance,H,fun _ ↦ D,fun _ ↦ 1/(q:ℝ),fun _ ↦ m*k,
    hd,fun _ ↦ hD,fun _ ↦ le_rfl,?_,?_⟩
  · have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) (div_le_self zero_le_one hq')).trans
      (Nat.cast_le.mpr hr)
  intro A y
  have hs (i : I) : Separated m (mean k (H i) D A y) :=
    separate k (H i) D hm (fun X b hh ↦ (h X b hh).2.2 i) A y
  exact (total (fun i ↦ mean k (H i) D A y)
    (fun i ↦ RepeatedTests.nonneg k (H i) D A y)
    (fun i ↦ RepeatedTests.le_one k (H i) D A y) hs hq (sum_perfect k D H h A y) k).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (by positivity))

def Witnesses (d m r : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (H : I → SetK) (q : ℕ),
    (∀ i, d ≤ (H i).card) ∧ Fintype.card I ≤ r ∧ 1 ≤ m ∧ 1 ≤ q ∧ Stable k D H m q

end

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

def Recognized (d : ℕ → ℕ) (D : ∀ i, ViewObserver i) :=
  ∃ L R : Polynomial ℕ, ∀ᶠ i in atTop,
    Witnesses i (D i) (d (atRoot i)) (L.eval i) (R.eval i)

theorem security (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : Small D P) (h : Recognized d D) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨L,R,ha⟩ := h
  apply RepeatedTests.security d hd hl P (L*Polynomial.X) R D
    (scaled R DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [ha] with i hi
  obtain ⟨I,hI,H,q,hb,hr,hm,hq,hs⟩ := hi
  rw [Polynomial.eval_mul,Polynomial.eval_X]
  exact approximate i _ H hb hr hm hq (hD i) hs

theorem combined (hl : Hard twoWidths) :
    Operational.Reusable fresh ∧ Operational.Through fresh 14 ∧
      ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P → Recognized twoWidths D →
        negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨hc,hg⟩ := PrecisionGates.twoWidths_family hl
  exact ⟨hc,hg,security twoWidths twoWidths_fits hl⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.StableMeans
