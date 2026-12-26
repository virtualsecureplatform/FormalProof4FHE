import FormalProof4FHE.LWE.GSWOneCircularOrbitCoverSandwich

/-! # Retaining the row permutation throughout the experiment -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.OrbitCover
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)
open Parity (combine flipBy walsh)
open LeftoverHash (binarySubsetSum)
open PermutationSpan (moves Code code_card orbit rankMean act weight bias energy average)
open NativeSpan (applyRow matrix_kernel)
open NativeProtocol (Approx)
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

/-! ## Keeping the permutation uniform through the independent draws -/

section

variable {n b : ℕ}
local notation "K" => Bits n

variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Data" => (Fin n → G) × G

variable (L : Fin n → Fin b)
local notation "family" => ((Fin n → G) × G) → (moves L) → Bits n → ℝ

theorem swap {X Y : Type} [Fintype X] [Fintype Y] (μ : ProbComp X) (F : X → Y → ℝ) :
    expectation μ (fun x ↦ 𝔼 y, F x y) = 𝔼 y, expectation μ (fun x ↦ F x y) := by
  simp only [expectation,Finset.expect_sum_comm,← Finset.mul_expect]

theorem rotate (J : (Data) → Bits n → ℝ) :
    (𝔼 u, bias u (J u)) = 𝔼 u, gap L u (fun p ↦ J (act p u)) := by
  unfold gap
  rw [Finset.expect_comm]
  have he (p : moves L) := PermutationSpan.act_mean p (fun u ↦ bias u (J u))
  simp only [he,Finset.expect_const Finset.univ_nonempty]

theorem swap_gap {X : Type} [Fintype X] (μ : ProbComp X) (A : X → family) :
    (𝔼 u, gap L u (fun p s ↦ expectation μ fun x ↦ A x u p s)) =
      expectation μ fun x ↦ 𝔼 u, gap L u (A x u) := by
  simp only [gap,PermutationSpan.bias,← expectation_const_mul,← swap]

theorem average_gap {X : Type} [Fintype X] (μ : ProbComp X) (A : X → family)
    {ε : ℝ} (h : ∀ x, |𝔼 u, gap L u (A x u)| ≤ ε) :
    |𝔼 u, gap L u (fun p s ↦ expectation μ fun x ↦ A x u p s)| ≤ ε := by
  rw [swap_gap]
  refine (PivotSpectrum.abs_draw _ _).trans ?_
  exact (Span.mono_E μ h).trans_eq (expectation_const μ ε)

theorem xor_twice (t b : K) : combine (combine t b) b = t := by
  ext i
  simp [Parity.combine]

def shift (b : K) : Equiv.Perm (Bits n) :=
  ⟨(combine · b),(combine · b),(xor_twice · b),(xor_twice · b)⟩

end

/-! ## Transferring the upper row permutation inside the fresh comparison -/

section

variable (k : ℕ) (d : ℕ → ℕ) {l : ℕ}
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "idx" => atRoot k
local notation "D" => d (atRoot k)
local notation "R" => (count (atRoot k)+count (atRoot k))
local notation "V" => ZMod (modulus (atRoot k))
local notation "Q" => ZMod (modulus k)
local notation "im" => Fin (d (atRoot k)) → ZMod (modulus (atRoot k))
local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "scaleOK" => atRoot k ≤ k
local notation "H" => OrientationBudget.rounds d k
local notation "Low" => Matrix (Fin N) (Fin M) (ZMod (padding k))
local notation "Seeds" => Fin M → Bits D × (Fin R → V) × (Fin R → V)
local notation "Body" => Fin M → Q
local notation "coinLaw" => ProbComp.sampleIID (count k) (NativeBias.coins
  (d (atRoot k)) (count (atRoot k)+count (atRoot k)) (narrow (atRoot k)))
local notation "freshLaw" => ProbComp.sampleIID (count k) (fresh k)
local notation "labels" => Fin N → Fin l

open NativeBias (shortMask body)
open HelperEntropy (modulus_split)

open MaskOrbit (table matrix input reorder permSeeds seeds_mean lifted_eq)
local notation "Data" => (Fin N → (im)) × (im)
local notation "full" => (Fin N → (im)) → (im) → Ks → ℝ

noncomputable def evaluated (hk : scaleOK) (L : labels) (F : Family) (c : Low)
    (a : im) (x : Seeds) (e : Body) (u : Data) :=
  table k L F c (shortMask (takeRows k) x u.1) (body (modulus_split k hk) x (u.2 + a) + e)

noncomputable def fixedMean (hk : scaleOK) (F : Family) (c : Low) : full :=
  fun T z s ↦ expectation (coinLaw) fun x ↦ expectation (freshLaw) fun e ↦
    payoff k d hk F c x e T z s

theorem permuted (hk : scaleOK) (L : labels) (F : Family) (c : Low)
    (a : im) (x : Seeds) (e : Body) (u : Data) (p : moves L) :
    evaluated k d hk L F c a x e u p =
    payoff k d hk F c (permSeeds (p.val.viaFintypeEmbedding (takeRows k)) x)
      e (act p u).1 ((act p u).2 + a) := by
  rw [payoff,simulate,PermutationSpan.act,lifted_eq]
  rfl

theorem joint (hk : scaleOK) (L : labels) (F : Family) (c : Low)
    (a : im) (u : Data) (p : moves L) (s : Ks) :
    PermutationSpan.shifted (fixedMean k d hk F c) a (act p u) s =
      expectation (coinLaw) fun x ↦ expectation (freshLaw) fun e ↦
        evaluated k d hk L F c a x e u p s := by
  simp only [permuted]
  exact (seeds_mean (p.val.viaFintypeEmbedding (takeRows k)) (narrow idx)
    (fun x ↦ expectation (freshLaw) fun e ↦
      payoff k d hk F c x e (act p u).1 ((act p u).2 + a) s)).symm

theorem permuted_bound (hk : scaleOK) (L : labels) (F : Family) (c : Low)
    {v : ℝ} (h : ∀ (a : im) (x : Seeds) (e : Body),
      |𝔼 u, gap L u (evaluated k d hk L F c a x e u)| ≤ v) :
    |contrast (low k d H) (fixedMean k d hk F c)| ≤ v := by
  rw [PermutationSpan.contrast_eq]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun r _ ↦ ?_)
  rw [rotate L]
  have ht := average_gap L (coinLaw) (fun x u p s ↦
    expectation (freshLaw) fun e ↦ evaluated k d hk L F c (low k d H r) x e u p s)
    (fun x ↦ average_gap L (freshLaw)
      (fun e u ↦ evaluated k d hk L F c (low k d H r) x e u) (h _ x))
  simpa only [← joint] using ht

end

end FormalProof4FHE.LWE.GSWOneCircular.OrbitCover
