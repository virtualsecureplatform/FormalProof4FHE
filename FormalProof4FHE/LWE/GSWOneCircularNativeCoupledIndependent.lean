import FormalProof4FHE.LWE.GSWOneCircularNativeCoupledLayout

/-! # Independent binary secrets on correlated public masks -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeCoupled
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

open NativeBias (uniform_average iid_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split high)
open LeftoverHash (binarySubsetSum)
open NativeExtend (medium)
open NativeTranspose (times transposed exchange)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Box" => NativeTranspose.Interior k
local notation "L" => (dimension k+1)*count k
local notation "Batch" => BatchTranscript (ZMod (modulus k)) (dimension k) ((dimension k+1)*count k)
local notation "signals" => batch (modulus k) (dimension k) ((dimension k+1)*count k) (width k)

abbrev Test (i : ℕ) :=
  let B := BatchTranscript (ZMod (modulus i)) (dimension i) ((dimension i+1)*count i)
  B × B → ProbComp Bool

noncomputable def samples := (size+1)*rowPolynomial

theorem length_eq : samples.eval k = L := by
  simp only [samples,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_mul,size_eq,
    rowPolynomial_eval]

noncomputable def independent (E : Box) (D : Test k) :=
  𝔼 t, 𝔼 s, sample (medium k) E D s t

noncomputable def common (E : Box) (D : Test k) :=
  𝔼 s, sample (medium k) E D s s

def TwoSides (E : Box) (D : Test k) (b : ℕ) :=
  (∀ B t f, Mixture signals (first E D B t f) b) ∧
    ∀ A v, Mixture signals (second E D A v) b

def Accurate (b : ℕ) (δ : ℝ) :=
  ∀ F : Batch → ProbComp Bool, Mixture signals F b → (𝔼 s, NativeExtend.deviation k F s) ≤ δ

theorem accurate (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i, Accurate i (P.eval i) (ε i) := by
  obtain ⟨ε,he,h⟩ := NativeExtend.secure hl samples P
  exact ⟨ε,he,fun i ↦ h i _ (length_eq i).ge⟩

theorem mean {b : ℕ} {δ : ℝ} (h : Accurate k b δ)
    {F : Batch → ProbComp Bool} (hf : Mixture signals F b) :
    |(𝔼 s, score (Tangent.Twin.fixed (medium k) L s) F) - score ($ᵗ Batch) F| ≤ δ := by
  rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty (score ($ᵗ Batch) F),
    ← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (h F hf)

theorem first_step (E : Box) (D : Test k) {b : ℕ} {δ : ℝ}
    (h : Accurate k b δ) (hd : TwoSides k E D b) (t : Ks) :
    |(𝔼 s, sample (medium k) E D s t) - intermediate (medium k) E D t| ≤ δ := by
  simp only [sample_eq,intermediate_first]
  rw [Finset.expect_comm]
  refine uniform_average _ _ fun B ↦ ?_
  rw [← HelperEntropy.exchange]
  exact iid_average _ _ _ fun f _ ↦ mean k h (hd.1 B t f)

theorem second_step (E : Box) (D : Test k) {b : ℕ} {δ : ℝ}
    (h : Accurate k b δ) (hd : TwoSides k E D b) :
    |(𝔼 t, intermediate (medium k) E D t) - uniform E D| ≤ δ := by
  simp only [intermediate_second,uniform_eq]
  rw [Finset.expect_comm]
  refine uniform_average _ _ fun A ↦ ?_
  rw [Finset.expect_comm]
  exact uniform_average _ _ fun v ↦ mean k h (hd.2 A v)

theorem finite (E : Box) (D : Test k) {b : ℕ} {δ : ℝ}
    (h : Accurate k b δ) (hd : TwoSides k E D b) :
    |independent k E D - uniform E D| ≤ δ + δ :=
  (abs_sub_le _ _ _).trans (add_le_add
    (uniform_average _ _ (first_step k E D h hd)) (second_step k E D h hd))

theorem independent_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (E : ∀ i, NativeTranspose.Interior i) (D : ∀ i, Test i)
    (hd : ∀ i, TwoSides i (E i) (D i) (P.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal |independent i (E i) (D i) - uniform (E i) (D i)|) := by
  obtain ⟨δ,hδ,h⟩ := accurate hl P
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (finite i _ _ (h i) (hd i)))
    (negligible_ofReal_add hδ hδ)

end FormalProof4FHE.LWE.GSWOneCircular.NativeCoupled
