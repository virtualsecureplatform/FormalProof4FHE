import FormalProof4FHE.LWE.GSWOneCircularRequestPairsSelection
import FormalProof4FHE.LWE.GSWOneCircularPrecisionGatesDegree
import FormalProof4FHE.LWE.GSWOneCircularDigitScheduleSecurity

/-! # Adaptive access to almost all positions in the reusable fresh key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RequestPairs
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
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativeParity (accept offset)
open NativePublic (run)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open RowRequests
open IntervalCover.Circuit.Gates.Validation (every)
open RequestGates (Gate Addresses Endpoints allFin)

/-! ## Adaptive access to all but a prescribed number of control row positions -/

section

variable (k : ℕ) {u l : ℕ}
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "S" => StoredParity.Circuit.wires k
local notation "O" => StoredParity.Circuit.View k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

variable {r b : ℕ} {δ : ℝ}

open NativeWord (ones)
open WordSwap (unequal)

variable {t : ℕ}

local notation "cols" => RowSwap.active k

open Tangent.Clique.Direct.Flip.Original (size size_eq)

noncomputable def price (P : Polynomial ℕ) :=
  let n := size
  let v := n*(P+1+1)
  let c := n*(n*(v+0+1+0+1)+n*(4*n+2))+n
  P+(v+(c+(c+1)+1)+1)

theorem price_eval (P : Polynomial ℕ) :
    (price P).eval k = P.eval k + cost N (P.eval k) := by
  simp only [price,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_zero,Polynomial.eval_ofNat,size_eq]
  rfl

/-- The reader requests t distinct positions after seeing the full
unordered collection of control rows, all public masks and all responses.
It leaves at least `left` positions unread. The address bits and the
reader itself have polynomial-size circuits. -/
def Reads (left r : ℕ) (D : offer) :=
  Mixture S D r ∧ ∃ (t : ℕ) (a : O → (Fin t ↪ Fin N)),
    t+left ≤ N ∧ Addresses S a r ∧ Causal cols (a ∘ save) ∧
    ∀ X Y, Related cols X Y → Agree (a (save X)) t X Y →
      accept (rawTest D) X = accept (rawTest D) Y

theorem install (P : Polynomial ℕ) (D : offer) {left : ℕ}
    (hl : 2*l ≤ left) (h : Reads k left (P.eval k) D) :
    RequestGates.Reads k l ((price P).eval k) D := by
  rw [price_eval]
  obtain ⟨hd,t,a,ht,ha,hc,hf⟩ := h
  have he : t+2*l ≤ N := by omega
  refine ⟨grow hd (Nat.le_add_right _ _),t,a,report he ∘ a,?_,fun i j ↦
    (ha i j).budget (Nat.le_add_right _ _),fun i j ↦
    (endpoint_gate a he ha i j).budget (Nat.le_add_left _ _)⟩
  refine ⟨hc,fun X ↦ free he _,fun X Y hr hu ↦ ⟨?_,hf X Y hr hu⟩⟩
  have heq : a (save X) = a (save Y) := by
    apply Function.Embedding.ext
    intro i
    exact Causal.through cols hc X Y hr t hu i (by omega)
  simp only [Function.comp_apply,heq]

theorem security (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (left : ℕ → ℕ)
    (hs : ∀ᶠ i in atTop, 6*(d (atRoot i)+i) ≤ left i)
    (hc : ∀ᶠ i in atTop, Reads i (left i) (P.eval i) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply RequestGates.original d hd hl (price P) D
  filter_upwards [hc,hs] with i hi ht
  exact install i P (D i) (by unfold RowSwap.pairs; omega) hi

end

/-! ## Explicit query limits at two binary LWE dimensions -/

section

open PrecisionGates (twoWidths twoWidths_fits)
open Operational (Reusable)

theorem native_bound : ∀ᶠ i in atTop, 6*(dimension (atRoot i)+i) ≤ (i+1)^3 := by
  filter_upwards [eventually_ge_atTop 1800000] with i hi
  have hd : 12*dimension (atRoot i) ≤ (i+1)^3 := by
    apply (Nat.pow_le_pow_iff_left (show (2:ℕ) ≠ 0 by decide)).mp
    calc
      _ = 144 * dimension (atRoot i)^2 := by ring
      _ ≤ 144 * (12500*(i+1)^5) := Nat.mul_le_mul_left _ (DigitSchedule.root_bound i (by omega))
      _ = 1800000*(i+1)^5 := by ring
      _ ≤ (i+1)*(i+1)^5 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have ht : 12*i ≤ (i+1)^3 := by
    calc
      _ ≤ (i+1)*(i+1) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ _ := by
        rw [← sq]
        exact Nat.pow_le_pow_right (by omega) (by decide)
  omega

theorem linear_bound : ∀ᶠ i in atTop, 6*(twoWidths (atRoot i)+i) ≤ 55*i := by
  filter_upwards [eventually_ge_atTop 21025] with i hi
  have hs : 145 ≤ Nat.sqrt i := Nat.le_sqrt.mpr hi
  have hr : (Nat.sqrt i)^2 ≤ i := by rw [sq]; exact Nat.le_sqrt.mp le_rfl
  unfold twoWidths atRoot
  nlinarith

theorem native_family (hl : Hard dimension) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hc : ∀ᶠ i in atTop, Reads i ((i+1)^3) (P.eval i) (D i)) :
    Reusable fresh ∧ negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) :=
  ⟨(Operational.native_family hl).1,
    security dimension (fun _ ↦ le_rfl) hl P D _ native_bound hc⟩

theorem linear_family (hl : Hard twoWidths) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hc : ∀ᶠ i in atTop, Reads i (55*i) (P.eval i) (D i)) :
    Reusable fresh ∧ negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) :=
  ⟨(PrecisionGates.twoWidths_family hl).1,
    security twoWidths twoWidths_fits hl P D _ linear_bound hc⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.RequestPairs
