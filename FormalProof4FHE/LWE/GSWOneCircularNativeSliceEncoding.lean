import FormalProof4FHE.LWE.GSWOneCircularNativeHybridSystems

/-! # Uniform mixtures of restricted complement patterns -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeSlice
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy
open NativeHints
open NativeAux

section

open BoundedMoment
open NativeCube (Dual PullsBack)
open LeftoverHash (binarySubsetSum)
variable {n u : ℕ} {I : Type} [Fintype I]

/-- Averaging over the restrictions and their free bits gives the original
uniform law. This property makes no reference to the observer. -/
def Uniform (σ : I → Bits u → Bits n) :=
  ∀ F : Bits n → ℝ, (𝔼 s, F s) = 𝔼 i, 𝔼 x, F (σ i x)

def Systematic (ι : Bits u → Bits n) :=
  ∀ i, ∃ j, ∀ x, ι x j = x i

theorem systematic_lift (G : Type) [AddCommGroup G] {ι : Bits u → Bits n}
    (h : Systematic ι) : PullsBack G ι := by
  choose j hj using h
  intro T
  let a := fun i (k : Fin n) ↦ if k = j i then T i else 0
  refine ⟨∑ i, a i,0,fun x ↦ ?_⟩
  rw [NativeCube.table_sum,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  unfold binarySubsetSum
  rw [Finset.sum_eq_single (j i)]
  · simp [a,hj]
  · intro b _ hb
    simp [a,hb]
  · simp

def join {w : ℕ} (π : (Fin u ⊕ Fin w) ≃ Fin n) : Bits u × Bits w ≃ Bits n :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (π.arrowCongr (Equiv.refl Bool))

def extend {w : ℕ} (π : (Fin u ⊕ Fin w) ≃ Fin n) (f : Bits u → Bits w)
    (y : Bits w) (x : Bits u) := join π (x,Parity.combine (f x) y)

theorem extend_systematic {w : ℕ} (π : (Fin u ⊕ Fin w) ≃ Fin n)
    (f : Bits u → Bits w) (y : Bits w) : Systematic (extend π f y) :=
  fun i ↦ ⟨π (.inl i), fun x ↦ by simp [extend,join]⟩

theorem extend_uniform {w : ℕ} (π : (Fin u ⊕ Fin w) ≃ Fin n)
    (f : Bits u → Bits w) : Uniform (extend π f) := by
  intro F
  rw [Finset.expect_comm]
  calc
    _ = 𝔼 p : Bits u × Bits w, F (join π p) :=
      (Fintype.expect_equiv (join π) _ _ (fun _ ↦ rfl)).symm
    _ = _ := by
      rw [← Finset.univ_product_univ,Finset.expect_product]
      apply Finset.expect_congr rfl
      intro x _
      symm
      exact Fintype.expect_equiv (Parity.flipBy (f x)) _ _ (fun _ ↦ rfl)

theorem uniform_mix {V : Type} [Fintype V] [Nonempty V] (σ : V → I → Bits u → Bits n)
    (h : ∀ i, Uniform (σ i)) :
    Uniform (fun p : V × I ↦ σ p.1 p.2) := by
  intro F
  rw [← Finset.univ_product_univ,Finset.expect_product]
  simp_rw [fun v ↦ (h v F).symm,Finset.expect_const Finset.univ_nonempty]

end

/-! ## Upper and lower bounds on a randomly restricted response -/

section

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open NativeProtocol (undo Efficient disclosed)
open NativeCube (Room Enough lowBits Dual PullsBack)
open NativeBias (correlated independentMean orbitBits)
open NativeHybrid (Accurate Certified error)
variable (k : ℕ) {u r b : ℕ} {I : Type} [Fintype I]
local notation "Ks" => Bits (dimension k)
local notation "im" => HelperEntropy.Image k
local notation "Scores" => HelperEntropy.Observation k → Bits (dimension k) → ℝ
local notation "Table" => (Fin (dimension k) → HelperEntropy.Image k) → HelperEntropy.Image k →
  Bits (dimension k) → ℝ
local notation "MapX" => (Fin (dimension k) → HelperEntropy.Image k) → HelperEntropy.Image k →
  HelperEntropy.Observation k
local notation "Half" => (1/2:ℝ)^k
local notation "Fits" => Room u (r+1) (NativeAux.bits k) b k
local notation "Forms" => I → HelperEntropy.Observation k → Bits (dimension k) → ℝ

theorem sandwich {R P a b c d : ℝ}
    (ha : a ≤ R) (hb : R ≤ b) (hc : c ≤ P) (hd : P ≤ d) :
    |R-P| ≤ |a-c| + |b-d| + (d-c) := by
  rw [abs_le]
  constructor
  · linarith [neg_le_abs (a-c),abs_nonneg (b-d)]
  · linarith [le_abs_self (b-d),abs_nonneg (a-c)]

theorem test_mono (D : im → im) (J K : Table) (s : Ks) (h : ∀ T z, J T z s ≤ K T z s) :
    correlated D J s ≤ correlated D K s ∧ independentMean J s ≤ independentMean K s :=
  ⟨Finset.expect_le_expect fun T _ ↦ Finset.expect_le_expect fun _ _ ↦ h T _,
    Finset.expect_le_expect fun T _ ↦ Finset.expect_le_expect fun z _ ↦ h T z⟩

theorem price [Nonempty I] (σ : I → Bits u → Ks) (L H : Forms) (Y : MapX) {δ : ℝ}
    (h : ∀ X, (𝔼 i, 𝔼 x, (H i X (σ i x) - L i X (σ i x))) ≤ δ) :
    (𝔼 i, 𝔼 x, (independentMean (fun T z ↦ H i (Y T z)) (σ i x) -
      independentMean (fun T z ↦ L i (Y T z)) (σ i x))) ≤ δ := by
  simp only [independentMean,← Finset.expect_sub_distrib]
  rw [NativeBias.swap_pairs]
  exact Finset.expect_le Finset.univ_nonempty fun T _ ↦
    Finset.expect_le Finset.univ_nonempty fun z _ ↦ h (Y T z)

theorem compare [Nonempty I] (σ : I → Bits u → Ks)
    (hs : ∀ i, PullsBack im (σ i)) (hr : Fits) (L : Forms) (Y : MapX)
    (h : ∀ i X, Dual r (2^b) (L i X ∘ σ i)) :
    (𝔼 i, 𝔼 x, |correlated (lowBits k (r+1)) (fun T z ↦ L i (Y T z)) (σ i x) -
      independentMean (fun T z ↦ L i (Y T z)) (σ i x)|) ≤ Half :=
  Finset.expect_le Finset.univ_nonempty fun i _ ↦
    NativeCube.compare_restricted k (hs i) hr (fun T z ↦ L i (Y T z))
      (fun T z ↦ h i (Y T z))

def Bracket (r b : ℕ) (σ : I → Bits u → Ks) (F : Scores) (δ : ℝ) :=
  ∃ L H : Forms, (∀ i X, Dual r (2^b) (L i X ∘ σ i)) ∧
    (∀ i X, Dual r (2^b) (H i X ∘ σ i)) ∧
    (∀ i X x, L i X (σ i x) ≤ F X (σ i x) ∧ F X (σ i x) ≤ H i X (σ i x)) ∧
    (∀ X, (𝔼 i, 𝔼 x, (H i X (σ i x) - L i X (σ i x))) ≤ δ)

theorem bracket_bound [Nonempty I] {σ : I → Bits u → Ks}
    (hs : ∀ i, PullsBack im (σ i)) (hu : Uniform σ) (hr : Fits)
    {F : Scores} {δ : ℝ} (h : Bracket k r b σ F δ) :
    Accurate k (r+1) F (Half + Half + δ) := by
  obtain ⟨L,H,hL,hH,hb,hg⟩ := h
  intro Y
  unfold error
  rw [hu]
  refine le_trans ?_ (add_le_add (add_le_add (compare k σ hs hr L Y hL)
    (compare k σ hs hr H Y hH)) (price k σ L H Y hg))
  simp only [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun i _ ↦ Finset.expect_le_expect fun x _ ↦ ?_
  have ha := test_mono k (lowBits k (r+1)) (fun T z ↦ L i (Y T z)) (fun T z ↦ F (Y T z))
    (σ i x) (fun T z ↦ (hb i (Y T z) x).1)
  have hc := test_mono k (lowBits k (r+1)) (fun T z ↦ F (Y T z)) (fun T z ↦ H i (Y T z))
    (σ i x) (fun T z ↦ (hb i (Y T z) x).2)
  exact sandwich ha.1 hc.1 ha.2 hc.2

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeSlice
