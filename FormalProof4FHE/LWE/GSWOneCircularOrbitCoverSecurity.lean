import FormalProof4FHE.LWE.GSWOneCircularOrbitCoverPermutation

/-! # From local approximation to security of the original stored key -/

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

/-! ## Pointwise error and mean width for the full stored response -/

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
local notation "Low" => Matrix (Fin N) (Fin M) (ZMod (padding k))
local notation "High" => Matrix (Fin N) (Fin M) V
local notation "Body" => Fin M → Q
local notation "labels" => Fin N → Fin l

open NativeBias (shortMask body)
open HelperEntropy (modulus_split)

open MaskOrbit (table matrix input reorder permSeeds seeds_mean lifted_eq)

def Admissible (L : labels) (r : ℕ) :=
  Fintype.card (Code L) * r * 2^(g+2*k) ≤ 2^N

def Certified (F : Family) (ε δ : ℝ) :=
  ∀ (b : Ks) (c : Low), ∃ (a : ℕ) (L : Fin N → Fin a) (r : ℕ), Admissible k d L r ∧
    ∀ (B : High) (y : Body), Covers L r ε δ (matrix k L F b c B y)

theorem room (L : labels) (r : ℕ) (h : Admissible k d L r) :
    Fintype.card (Code L) * (Fintype.card (im):ℝ) * r ≤
      (Fintype.card (Bits N):ℝ) * Half^2 := by
  rw [ProjectionSize.card,Nat.cast_pow,Nat.cast_ofNat,show Fintype.card (Bits N) = 2^N by
    simp [Bits],Nat.cast_pow,Nat.cast_ofNat,← pow_mul,mul_comm k 2,one_div,inv_pow,
    ← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have ht : Fintype.card (Code L) * (r:ℝ) * 2^(g+2*k) ≤ (2:ℝ)^N := by
    unfold Admissible at h
    exact_mod_cast h
  rw [pow_add] at ht
  apply le_trans (le_of_eq ?_) ht
  ring

theorem before (L : labels) (F : Family) (b : Ks) (c : Low) (B : High) (y : Body)
    {ε δ : ℝ} {r : ℕ} (h : Covers L r ε δ (matrix k L F b c B y)) :
    Covers L r ε δ (table k L (sample k b id F) c B y) := by
  have he : table k L (sample k b id F) c B y =
      fun p s ↦ matrix k L F b c B y p (shift b s) := by
    ext p s
    simp only [MaskOrbit.table,Matrix.of_apply,pay,sample,post_score,matrix,id_eq,shift,Equiv.coe_fn_mk]
  rw [he]
  exact pull L _ h (shift b)

theorem finite (hk : scaleOK) (F : Family) {ε δ : ℝ} (hε : 0 ≤ ε)
    (hf : Certified k d F ε δ) :
    OrientationResidual.residual k d F ≤ Half + 2*ε + δ := by
  rw [OrientationResidual.residual,dite_eq_left hk,ProjectionCells.dependent_eq,
    ProjectionCells.separate_eq]
  change |contrast (low k d H) (response k d hk F)| ≤ _
  let J := fun (b : Ks) (c : Low) ↦ fixedMean k d hk (sample k b id F) c
  refine MaskOrbit.uniform _ (fun b T z s ↦ 𝔼 c, J b c T z s) ?_
  intro b
  refine MaskOrbit.uniform _ (J b) ?_
  intro c
  obtain ⟨a,L,r,hr,ht⟩ := hf b c
  refine permuted_bound k d hk L _ _ ?_
  intro t x e
  refine compare L (fun u ↦ evaluated k d hk L (sample k b id F) c t x e u) hε
    (by positivity : 0 ≤ Half) (room k d L r hr) ?_
  intro u
  exact before k L F b c _ _ (ht _ _)

end

/-! ## Randomized approximations of orientation responses on each batch -/

section

variable (k : ℕ) (d : ℕ → ℕ) {l : ℕ}
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "V" => ZMod (modulus (atRoot k))
local notation "Q" => ZMod (modulus k)
local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "Low" => Matrix (Fin N) (Fin M) (ZMod (padding k))
local notation "High" => Matrix (Fin N) (Fin M) V
local notation "Body" => Fin M → Q

open NativeBias (shortMask body)
open HelperEntropy (modulus_split)

open MaskOrbit (table matrix input reorder permSeeds seeds_mean lifted_eq)

open MaskOrbit (single allowance overhead)

def Randomized (F : Family) (ε : ℝ) :=
  ∀ (b : Ks) (c : Low) (B : High) (y : Body),
    Approx (matrix k (single N) F b c B y) (2^(allowance d k)) ε

theorem randomized_cover (hc : MaskOrbit.overhead d k ≤ N) (F : Family) {ε : ℝ}
    (hf : Randomized k d F ε) : Certified k d F ε 0 := by
  intro b c
  exact ⟨1,single N,2^(allowance d k),MaskOrbit.fit k d hc,fun B y ↦
    exact_cover _ _ (hf b c B y)⟩

theorem original (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (f : ∀ i, ViewObserver i) (hf : Small f P)
    (ε δ : ℕ → ℝ) (hp : ∀ᶠ i in atTop, 0 ≤ ε i)
    (hε : negligible (fun i ↦ ENNReal.ofReal (ε i)))
    (hδ : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (hs : ∀ᶠ i in atTop, Certified i d (restored i (f i)) (ε i) (δ i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  apply (OrientationResidual.test_iff d hd hl P f hf).mpr
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible
      (negligible_ofReal_add hε hε)) hδ)
  filter_upwards [StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix.smaller,hp,hs]
    with i hi he ht
  apply ENNReal.ofReal_le_ofReal
  rw [← two_mul]
  exact finite i d hi _ he ht

/-- Shared coins may have a different finite distribution at every
fixed batch. The stored observer itself has the given circuit budget. -/
theorem randomized (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (f : ∀ i, ViewObserver i) (hf : Small f P)
    (ε : ℕ → ℝ) (hp : ∀ᶠ i in atTop, 0 ≤ ε i)
    (hε : negligible (fun i ↦ ENNReal.ofReal (ε i)))
    (hs : ∀ᶠ i in atTop, Randomized i d (restored i (f i)) (ε i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  apply original d hd hl P f hf ε (fun _ ↦ 0) hp hε
  · simp only [ENNReal.ofReal_zero]
    exact negligible_zero
  filter_upwards [hs,MaskOrbit.vanishing d hd 1] with i ht hi
  rw [one_mul] at hi
  exact randomized_cover i d hi _ ht

end

end FormalProof4FHE.LWE.GSWOneCircular.OrbitCover
