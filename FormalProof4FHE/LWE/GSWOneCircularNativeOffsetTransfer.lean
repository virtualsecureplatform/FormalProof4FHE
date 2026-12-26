import FormalProof4FHE.LWE.GSWOneCircularNativeOffsetFiber

/-! # An averaged transfer for the squared response -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeOffset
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
open NativeSpan (mass applyRow matrix_kernel)
open NativeMeasure (adjust countAt parity applyBit law)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "S" => StoredParity.Circuit.wires k
local notation "offer" => ViewObserver k

open NativeDiagonal (probe energy)
open NativeMeasure (Marks Hides self)
local notation "Seen" => Bits (dimension k) → ProbComp (StoredParity.Circuit.View k)
open NativeOrbit (actual contrast key reference responseDiff Secure Views Near)
open HelperEntropy (modulus_split)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed (total)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
local notation "fees" P:arg => (queryPoly P + queryPoly P + 1)

open NativeOrbit (pairMean rotations jointly jointly_size as_expectation)
open NativeMeasure (apply_budget)

def AverageNear (V U : Seen) (r : ℕ) (ε : ℝ) :=
  ∀ d : offer, Mixture S d r → (𝔼 s, |score (V s) d - score (U s) d|) ≤ ε

theorem mean_pair (P : Polynomial ℕ) {V U : Seen} {ε : ℝ}
    (h : AverageNear k V U ((fees P).eval k) ε) (d : offer) (hd : Mixture S d (P.eval k))
    (x y : Ks) :
    (𝔼 s, |pairMean k V d s x y - pairMean k U d s x y|) ≤ (ε+ε)+(ε+ε) := by
  let A := fun b c ↦ jointly (rotations k d b x) (rotations k d c y)
  have hh (b c : Bool) := h (A b c)
    (by
      rw [Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one]
      exact jointly_size (apply_budget k P _ _ hd _) (apply_budget k P _ _ hd _))
  refine le_trans ?_ (add_le_add (add_le_add (hh false false) (hh false true))
    (add_le_add (hh true false) (hh true true)))
  simp only [← Finset.expect_add_distrib,A]
  apply Finset.expect_le_expect
  intro s _
  rw [NativeOrbit.pair_formula,NativeOrbit.pair_formula,sub_sub_sub_comm]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;> rw [sub_sub_sub_comm] <;>
    exact abs_sub _ _

theorem compare (P : Polynomial ℕ) {V U : Seen} {ε : ℝ}
    (h : AverageNear k V U ((fees P).eval k) ε) (d : offer) (hd : Mixture S d (P.eval k)) :
    |contrast k V d - contrast k U d| ≤ (ε+ε)+(ε+ε) := by
  rw [NativeOrbit.contrast_formula,NativeOrbit.contrast_formula]
  conv_lhs =>
    arg 1
    lhs
    rw [Finset.expect_comm]
    arg 2
    ext
    rw [Finset.expect_comm]
  conv_lhs =>
    arg 1
    rhs
    rw [Finset.expect_comm]
    arg 2
    ext
    rw [Finset.expect_comm]
  refine uniform_average _ _ fun x ↦ uniform_average _ _ fun y ↦ ?_
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (le_trans ?_ (mean_pair k P h d hd x y))
  apply Finset.expect_le_expect
  intro s _
  rw [← mul_sub,abs_mul]
  rcases Parity.unit s (Parity.combine x y) with he|he <;> simp [he]

def genuine : Views := fun i s ↦
  if h : atRoot i ≤ i then NativeAux.compressedView i h s (NativeMeasure.self i s) else key i s

theorem agree (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) :
    negligible (fun i ↦ ENNReal.ofReal
      |contrast i (key i) (d i) - contrast i (genuine i) (d i)|) := by
  obtain ⟨ε,he,ht⟩ := NativeAux.transfer hl (fees P)
  have hn := negligible_ofReal_add he he
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hn hn)
  filter_upwards [smaller,ht] with i hk hi
  refine ENNReal.ofReal_le_ofReal (compare i P ?_ _ (hd i))
  intro f hf
  simp only [genuine,dite_eq_left hk]
  exact hi hk (NativeMeasure.self i) (fun _ ↦ f) (fun _ ↦ hf)

theorem circular_iff (hl : Hard dimension) : Circular ↔ Secure genuine := by
  rw [NativeOrbit.circular_iff hl]
  constructor
  · intro h P d hd
    refine negligible_of_le ?_ (negligible_ofReal_add (h P d hd) (agree hl P d hd))
    intro i
    apply ENNReal.ofReal_le_ofReal
    linarith only [neg_le_abs (contrast i (key i) (d i) - contrast i (genuine i) (d i))]
  intro h P d hd
  refine negligible_of_le ?_ (negligible_ofReal_add (h P d hd) (agree hl P d hd))
  intro i
  apply ENNReal.ofReal_le_ofReal
  linarith only [le_abs_self (contrast i (key i) (d i) - contrast i (genuine i) (d i))]

end FormalProof4FHE.LWE.GSWOneCircular.NativeOffset
