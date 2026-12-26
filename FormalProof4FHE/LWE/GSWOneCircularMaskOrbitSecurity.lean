import FormalProof4FHE.LWE.GSWOneCircularMaskOrbitCoupling

/-! # A separate rank bound on the upper rows of each stored batch -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskOrbit
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)
open Parity (combine flipBy walsh)
open LeftoverHash (binarySubsetSum)
open PermutationSpan (moves Code code_card orbit rankMean)
open NativeBias (correlated independentMean)
open WalshBand (contrast)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open NativeDisclosure (restored)
open ProjectionCells (response)
open OrientationBudget (rounds ratio)
open NativeWindow (prepare sample post_score)
open HelperEntropy (padding exchange)
open NativeBias (coins pay takeRows)
open ProjectionSize (payoff simulate low)
open FormalProof4FHE.BlockBinary

/-! ## Averaging the comparison over hidden sampling coins -/

section

variable {G : Type} [AddCommGroup G] [Fintype G] [SampleableType G]
variable {n : ℕ} {X : Type} [Fintype X]
local notation "test" => (Fin n → G) → G → Bits n → ℝ

theorem law (D : G → G) (μ : ProbComp X) (J : X → test) {ε : ℝ}
    (h : ∀ x, |contrast D (J x)| ≤ ε) :
    |contrast D (fun T z s ↦ expectation μ fun x ↦ J x T z s)| ≤ ε := by
  simp only [contrast,correlated,independentMean,← exchange]
  exact NativeBias.iid_average μ _ _ fun x _ ↦ h x

theorem uniform [SampleableType X] (D : G → G) (J : X → test) {ε : ℝ}
    (h : ∀ x, |contrast D (J x)| ≤ ε) :
    |contrast D (fun T z s ↦ 𝔼 x, J x T z s)| ≤ ε := by
  simpa only [SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card] using law D ($ᵗ X) J h

end

/-! ## From a rank bound on raw upper rows to the projected comparison -/

section

variable (k : ℕ) (d : ℕ → ℕ) {l : ℕ}
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "D" => d (atRoot k)
local notation "R" => (count (atRoot k)+count (atRoot k))
local notation "V" => ZMod (modulus (atRoot k))
local notation "Q" => ZMod (modulus k)
local notation "im" => Fin (d (atRoot k)) → ZMod (modulus (atRoot k))
local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "scaleOK" => atRoot k ≤ k
local notation "H" => OrientationBudget.rounds d k
local notation "g" => ProjectionSize.length d k
local notation "Half" => (1/2:ℝ)^k
local notation "Tmat" => Fin N → (im)
local notation "Low" => Matrix (Fin N) (Fin M) (ZMod (padding k))
local notation "High" => Matrix (Fin N) (Fin M) V
local notation "Seeds" => Fin M → Bits D × (Fin R → V) × (Fin R → V)
local notation "Body" => Fin M → Q
local notation "coinLaw" => ProbComp.sampleIID (count k) (NativeBias.coins
  (d (atRoot k)) (count (atRoot k)+count (atRoot k)) (narrow (atRoot k)))
local notation "freshLaw" => ProbComp.sampleIID (count k) (fresh k)
local notation "labels" => Fin N → Fin l

open NativeBias (shortMask body)
open HelperEntropy (modulus_split)

def Fits (L : labels) (F : Family) (c : Low) :=
  ∀ (B : High) (y : Body), Fintype.card (Code L) * (table k L F c B y).rank *
    2^(g+2*k) ≤ 2^N

theorem fits_response (hk : scaleOK) (L : labels) (F : Family) (c : Low)
    (h : Fits k d L F c) (x : Seeds) (e : Body) :
    PermutationSpan.Fits k d (coupled k d hk L F c x e) := by
  refine ⟨l,L,?_⟩
  rw [rankMean,Finset.mul_expect,Finset.expect_mul]
  apply Finset.expect_le Finset.univ_nonempty
  rintro ⟨T,z⟩ _
  have hu := rank_le k d hk L F c x e T z
  have hv := Nat.mul_le_mul_right (2^(g+2*k)) (Nat.mul_le_mul_left (Fintype.card (Code L)) hu)
  exact_mod_cast hv.trans (h _ _)

theorem coupled_bounded (hk : scaleOK) (L : labels) (F : Family) (c : Low)
    (x : Seeds) (e : Body) (T : Tmat) (z : im) (s : Ks) :
    |coupled k d hk L F c x e T z s| ≤ 1 := by
  rw [coupled_eq,payoff,pay,abs_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one).trans_eq ENNReal.toReal_one

theorem fixed (hk : scaleOK) (L : labels) (F : Family) (c : Low)
    (h : Fits k d L F c) :
    |contrast (low k d H) (fun T z s ↦
      expectation (coinLaw) fun x ↦ expectation (freshLaw) fun e ↦
        payoff k d hk F c x e T z s)| ≤ Half := by
  simp_rw [← mean_eq k d hk L]
  refine law _ (coinLaw) (fun x T z s ↦ expectation (freshLaw) fun e ↦
    coupled k d hk L F c x e T z s) ?_
  intro x
  exact law _ (freshLaw) (coupled k d hk L F c x) fun e ↦
    PermutationSpan.compare_native k d _ (coupled_bounded k d hk L F c x e)
      (fits_response k d hk L F c h x e) _

end

/-! ## Row permutation ranks on the original fresh GSW layout -/

section

variable (k : ℕ) (d : ℕ → ℕ) {l : ℕ}
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "V" => ZMod (modulus (atRoot k))
local notation "Q" => ZMod (modulus k)
local notation "im" => Fin (d (atRoot k)) → ZMod (modulus (atRoot k))
local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "scaleOK" => atRoot k ≤ k
local notation "H" => OrientationBudget.rounds d k
local notation "g" => ProjectionSize.length d k
local notation "Half" => (1/2:ℝ)^k
local notation "Tmat" => Fin N → (im)
local notation "Low" => Matrix (Fin N) (Fin M) (ZMod (padding k))
local notation "High" => Matrix (Fin N) (Fin M) V
local notation "Body" => Fin M → Q
local notation "coinLaw" => ProbComp.sampleIID (count k) (NativeBias.coins
  (d (atRoot k)) (count (atRoot k)+count (atRoot k)) (narrow (atRoot k)))
local notation "freshLaw" => ProbComp.sampleIID (count k) (fresh k)
local notation "labels" => Fin N → Fin l

open NativeBias (shortMask body)
open HelperEntropy (modulus_split)

/-- The orderings of a single matrix of upper mask rows, with the
forced bits, low digits and response words held fixed. The column
index is the orientation given to the original observer family. -/
noncomputable def matrix (L : labels) (F : Family) (b : Ks) (c : Low) (B : High) (y : Body) :
    Matrix (moves L) Ks ℝ :=
  Matrix.of fun p ↦ pay k F (prepare k b (input k c (reorder p.val B) y))

def Local (F : Family) :=
  ∀ (b : Ks) (c : Low), ∃ (a : ℕ) (L : Fin N → Fin a), ∀ (B : High) (y : Body),
    Fintype.card (Code L) * (matrix k L F b c B y).rank * 2^(g+2*k) ≤ 2^N

theorem transfer (F : Family) (hf : Local k d F) (b : Ks) (c : Low) :
    ∃ (a : ℕ) (L : Fin N → Fin a), Fits k d L (sample k b id F) c := by
  obtain ⟨a,L,h⟩ := hf b c
  refine ⟨a,L,?_⟩
  intro B y
  have he : table k L (sample k b id F) c B y =
      (matrix k L F b c B y).submatrix id (fun s ↦ combine s b) := by
    ext p s
    simp only [table,Matrix.of_apply,pay,sample,post_score,Matrix.submatrix_apply,matrix,id_eq]
  rw [he]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Matrix.rank_submatrix_le _ _ _))).trans
    (h B y)

theorem finite (hk : scaleOK) (F : Family) (hf : Local k d F) :
    OrientationResidual.residual k d F ≤ Half := by
  rw [OrientationResidual.residual,dite_eq_left hk,ProjectionCells.dependent_eq,
    ProjectionCells.separate_eq]
  change |contrast (low k d H) (response k d hk F)| ≤ Half
  let J := fun (b : Ks) (c : Low) (T : Tmat) (z : im) (s : Ks) ↦
    expectation (coinLaw) fun x ↦ expectation (freshLaw) fun e ↦
      payoff k d hk (sample k b id F) c x e T z s
  refine uniform _ (fun b T z s ↦ 𝔼 c, J b c T z s) ?_
  intro b
  refine uniform _ (J b) ?_
  intro c
  obtain ⟨a,L,h⟩ := transfer k d F hf b c
  exact fixed k d hk L _ c h

theorem original (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (f : ∀ i, ViewObserver i) (hf : Small f P)
    (hs : ∀ᶠ i in atTop, Local i d (restored i (f i))) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  apply (OrientationResidual.test_iff d hd hl P f hf).mpr
  refine negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible
  filter_upwards [StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix.smaller,hs] with i hi ht
  exact ENNReal.ofReal_le_ofReal (finite i d hi _ ht)

end

end FormalProof4FHE.LWE.GSWOneCircular.MaskOrbit
