import FormalProof4FHE.LWE.GSWOneCircularNativeOrbitFamily

/-! # Transfer of the second moment under conditional indistinguishability -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeOrbit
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
local notation "Store" => StoredParity.Circuit.View k
local notation "Seen" => Bits (dimension k) → ProbComp (StoredParity.Circuit.View k)
local notation "sign" u:arg v:arg => (Parity.walsh u v : ℝ)
open Sketch (accept)
open NativeMeasure (randomGap fairGap)
local notation "Xor" a:arg b:arg => (Parity.combine a b)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Reorder.Block.Fixed (total)
open SquaredBias (expectation_sub)
open NativeMeasure (apply_law apply_budget)
open NativeBias (Transfer shiftedView)
local notation "fees" P:arg => (queryPoly P + queryPoly P + 1)

def Near (V U : Seen) (r : ℕ) (ε : ℝ) :=
  ∀ s d, Mixture S d r → |score (V s) d - score (U s) d| ≤ ε

noncomputable def pairMean (V : Seen) (d : offer) (s x y : Ks) :=
  expectation (V s) fun Y ↦
    (accept (rotations k d false x Y) - accept (rotations k d true x Y)) *
    (accept (rotations k d false y Y) - accept (rotations k d true y Y))

theorem pair_formula (V : Seen) (d : offer) (s x y : Ks) :
    pairMean k V d s x y =
      (score (V s) (jointly (rotations k d false x) (rotations k d false y)) -
        score (V s) (jointly (rotations k d false x) (rotations k d true y))) -
      (score (V s) (jointly (rotations k d true x) (rotations k d false y)) -
        score (V s) (jointly (rotations k d true x) (rotations k d true y))) := by
  simp only [pairMean,as_expectation,agree,sub_mul,mul_sub,expectation_sub]
  ring

theorem contrast_formula (V : Seen) (d : offer) :
    contrast k V d = 𝔼 s, 𝔼 x, 𝔼 y, sign s (Xor x y) * pairMean k V d s x y := by
  have he (s : Ks) (Y : Store) :
      (responseDiff k d s Y)^2 = 𝔼 x, 𝔼 y, sign s (Xor x y) *
        ((accept (rotations k d false x Y) - accept (rotations k d true x Y)) *
          (accept (rotations k d false y Y) - accept (rotations k d true y Y))) := by
    rw [responseDiff,point,point,← NativeDiagonal.probe_linear,NativeDiagonal.probe,
      sq,Finset.expect_mul_expect]
    refine Finset.expect_congr rfl fun x _ ↦ Finset.expect_congr rfl fun y _ ↦ ?_
    rw [NativeBias.character]
    ring
  simp only [contrast,he,HelperEntropy.exchange,expectation_const_mul,pairMean]

theorem compare_pair (P : Polynomial ℕ) {V U : Seen} {ε : ℝ}
    (h : Near k V U ((fees P).eval k) ε) (d : offer) (hd : Mixture S d (P.eval k))
    (s x y : Ks) : |pairMean k V d s x y - pairMean k U d s x y| ≤ (ε+ε)+(ε+ε) := by
  have hh (b c : Bool) := h s (jointly (rotations k d b x) (rotations k d c y))
    (by
      rw [Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one]
      exact jointly_size (apply_budget k P _ _ hd _) (apply_budget k P _ _ hd _))
  have hu {a b c e : ℝ} (h₁ : |a-c| ≤ ε) (h₂ : |b-e| ≤ ε) :
      |(a-b)-(c-e)| ≤ ε+ε := by
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add h₁ h₂)
  rw [pair_formula,pair_formula,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add
    (hu (hh false false) (hh false true)) (hu (hh true false) (hh true true)))

theorem compare (P : Polynomial ℕ) {V U : Seen} {ε : ℝ}
    (h : Near k V U ((fees P).eval k) ε) (d : offer) (hd : Mixture S d (P.eval k)) :
    |contrast k V d - contrast k U d| ≤ (ε+ε)+(ε+ε) := by
  rw [contrast_formula,contrast_formula]
  refine uniform_average _ _ fun s ↦ uniform_average _ _ fun x ↦ uniform_average _ _ fun y ↦ ?_
  rw [← mul_sub,abs_mul]
  rcases Parity.unit s (Xor x y) with he|he <;> simpa [he] using compare_pair k P h d hd s x y

def Close (V U : Views) := ∀ P : Polynomial ℕ, ∃ ε : ℕ → ℝ,
  negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
    ∀ᶠ i in atTop, Near i (V i) (U i) (P.eval i) (ε i)

theorem Close.symmetric {V U : Views} (h : Close V U) : Close U V := by
  intro P
  obtain ⟨ε,he,ht⟩ := h P
  refine ⟨ε,he,?_⟩
  filter_upwards [ht] with i hi
  intro s d hd
  rw [abs_sub_comm]
  exact hi s d hd

theorem Close.secure {V U : Views} (h : Close V U) (hu : Secure U) : Secure V := by
  intro P d hd
  obtain ⟨ε,he,ht⟩ := h (fees P)
  have hn := negligible_ofReal_add he he
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add (hu P d hd) (negligible_ofReal_add hn hn))
  filter_upwards [ht] with i hi
  apply ENNReal.ofReal_le_ofReal
  have hh := (le_abs_self _).trans (compare i P hi _ (hd i))
  linarith

theorem Close.iff {V U : Views} (h : Close V U) : Secure V ↔ Secure U :=
  ⟨h.symmetric.secure,h.secure⟩

end FormalProof4FHE.LWE.GSWOneCircular.NativeOrbit
