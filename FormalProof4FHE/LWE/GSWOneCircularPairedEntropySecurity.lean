import FormalProof4FHE.LWE.GSWOneCircularPairedEntropyComparison
import FormalProof4FHE.LWE.GSWOneCircularFreshLabelsEstimates

/-! # Paired LWE with prior advice under binary LWE -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PairedEntropy

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open LeftoverHash (binarySubsetSum)
open Restriction (Masks)
open BoundedMoment
open NativeBias (coins uniform_average)
open PairedCompression (counts translated)
open PairedAverage (profile partialMean sampled profile_unit partial_unit)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.Reorder.Block (cubic fits)
open PairedSecurity (innerNoise innerRadius inner_bound price price_eval)
open NativeCoupled (sample uniform)
open NativeExtend (medium)
open NativeHints (deviation)
open FreshEntropy (Source)

/-! ## Uniform circuit guarantees under binary LWE -/

section

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open NativeCoupled (samples length_eq)
open PairedConditional (loss loss_small)
open Tangent.Clique.Direct.MaskCell.Block.Dimension (raise_dimension)

theorem close (hl : Hard cubic) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧ ∀ i, Close i (P.eval i) (ε i) := by
  obtain ⟨δ,hδ,hh⟩ := PairedSecurity.single hl samples (price+P)
  have ht := scaled size hδ
  refine ⟨fun i ↦ ((dimension i:ℝ) * δ i + (dimension i:ℝ) * δ i) + loss i,?_,?_⟩
  · simpa only [size_eq] using negligible_ofReal_add (negligible_ofReal_add ht ht) loss_small
  intro i E F hf
  have h := hh i
  rw [length_eq,Polynomial.eval_add,price_eval] at h
  exact PairedAverage.compare_sample
    (show modulus i = 2^width i by unfold modulus; rfl) (innerNoise i)
    (radius i) (retries i) (innerRadius i) E F (inner_bound i) hf
    (h _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ (fits i)))) (h _ le_rfl)

theorem independent (hl : Hard cubic) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i, Independent i (P.eval i) (δ i) := by
  obtain ⟨δ,hδ,h⟩ := NativeCoupled.accurate (raise_dimension fits hl) (NativeCoupled.polynomial P)
  exact ⟨_,negligible_ofReal_add hδ hδ,fun i E F hf ↦
    NativeCoupled.finite i E F (h i) (NativeCoupled.two_sides i P E F hf)⟩

local notation "half" k:arg => (1/2:ℝ)^k

theorem small {ε δ : ℕ → ℝ} (hε : negligible (fun i ↦ ENNReal.ofReal (ε i)))
    (hδ : negligible (fun i ↦ ENNReal.ofReal (δ i))) :
    negligible (fun i ↦ ENNReal.ofReal
      (fee i (ε i) + (fee i (ε i) + δ i) + 2 * half i)) := by
  have hh := DiscreteGaussianTail.half_pow_negligible
  have hf := negligible_ofReal_add hε (negligible_ofReal_add hh hε)
  simp_rw [two_mul]
  exact negligible_ofReal_add (negligible_ofReal_add hf (negligible_ofReal_add hf hδ))
    (negligible_ofReal_add hh hh)

/-- The collision budget includes the compressed binary and modular
projections, and the number of possible descriptions at one label. -/
def Budget (k l : ℕ) {J : Type} [Fintype J] (b : J → ℝ) :=
  (∑ a, b a) * (volume (dimension k) (cubic k) (modulus k) l:ℝ) ≤ (half k)^2

theorem advice (hl : Hard cubic) (P : Polynomial ℕ) :
    ∃ γ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (γ i)) ∧
      ∀ (i : ℕ) (J L : Type) [Fintype J] [Fintype L]
        (μ : J → Bits (dimension i) → ℝ) (b : J → ℝ)
        (E : J → NativeTranspose.Interior i) (F : J → NativeCoupled.Test i)
        (z : J → Bits (dimension i) → L),
        Source i μ b → Budget i (Fintype.card L) b →
        (∀ a, Mixture (NativeLinearHint.signals i) (F a) (P.eval i)) →
        (∀ a, Describes (E a) (F a) (μ a) id (z a)) → error i μ E F ≤ γ i := by
  obtain ⟨ε,hε,h⟩ := close hl P
  obtain ⟨δ,hδ,hi⟩ := independent hl P
  refine ⟨_,small hε hδ,?_⟩
  intro i J L _ _ μ b E F z hs hb hf hz
  refine (bound i (h i) (hi i) μ b hs E F hf z hz).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_iff).mpr ⟨by positivity,hb⟩) (by norm_num)

end

/-! ## Exact transpose with arbitrary prior information -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => cubic k
local notation "Q" => modulus k
local notation "Test" => NativeCoupled.Test k
local notation "half" k:arg => (1/2:ℝ)^k

def reserve := FreshEntropy.reserve k D + width k * D

theorem pay {J : Type} [Fintype J] (b : J → ℝ) (hb : (∑ a, b a) ≤ half (reserve k)) :
    Budget k 1 b := by
  have he : Q^D = 2^(width k * D) := by
    rw [show Q = 2^width k by unfold modulus; rfl,← pow_mul]
  have hc (x : ℝ) (hx : x ≤ half (FreshEntropy.reserve k D)) :
      x * (((N+1)^D:ℕ):ℝ) ≤ (half k)^2 := by
    have hp := FreshEntropy.pay k D (fun _ : Unit ↦ x) (by simpa only [Fintype.sum_unique] using hx)
    rw [Fintype.sum_unique] at hp
    exact (Real.sqrt_le_iff.mp hp).2
  rw [Budget,volume,one_mul,Nat.cast_mul,he,← mul_assoc,mul_right_comm,
    Nat.cast_pow (2:ℕ),Nat.cast_ofNat]
  apply hc
  rw [reserve,pow_add,div_pow (1:ℝ) 2 (width k * D),one_pow,mul_one_div] at hb
  exact (le_div_iff₀ (by positivity)).mp hb

end

/-- With an exact transpose there is no description hypothesis on
the observer. Side information can be randomized and can select F. -/
theorem transpose (hl : Hard cubic) (P : Polynomial ℕ) :
    ∃ γ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (γ i)) ∧
      ∀ (i : ℕ) (J : Type) [Fintype J]
        (μ : J → Bits (dimension i) → ℝ) (b : J → ℝ) (F : J → NativeCoupled.Test i),
        Source i μ b → (∑ a, b a) ≤ (1/2:ℝ)^reserve i →
        (∀ a, Mixture (NativeLinearHint.signals i) (F a) (P.eval i)) →
        error i μ (fun _ ↦ 0) F ≤ γ i := by
  obtain ⟨γ,hγ,h⟩ := advice hl P
  refine ⟨γ,hγ,?_⟩
  intro i J _ μ b F hs hb hf
  refine h i J Unit μ b (fun _ ↦ 0) F (fun _ _ ↦ ()) hs ?_ hf ?_
  · rw [Fintype.card_unit]
    exact pay i b hb
  exact fun a s t _ _ _ ↦ PairedCompression.covers_zero (F a) s t rfl

/-! ## Noisy advice before a translated transpose experiment -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Box" => NativeTranspose.Interior k
local notation "Test" => NativeCoupled.Test k
local notation "Law" => NativeCoupled.sample (medium k)

variable {J : Type} [Fintype J]

noncomputable def conditional (E : Box) (F : Test) (s : Ks) :=
  |Law E F s s - uniform E F|

def Compatible (p : Ks → J → ℝ) (E : J → Box) (F : J → Test) :=
  ∀ a s t, p s a ≠ 0 → p t a ≠ 0 →
    translated (E a) (F a) s = translated (E a) (F a) t

theorem joint (p : Ks → J → ℝ) (E : J → Box) (F : J → Test) :
    error k (FreshLabels.joint k p) E F =
      𝔼 s, ∑ a, p s a * conditional k (E a) (F a) s := by
  rw [error,Finset.sum_comm,Fintype.expect_eq_sum_div_card]
  simp only [FreshLabels.joint,conditional,div_mul_eq_mul_div,← Finset.sum_div]

omit [Fintype J] in
theorem compatible (p : Ks → J → ℝ) (E : J → Box) (F : J → Test)
    (hc : Compatible k p E F) (a : J) :
    Describes (E a) (F a) (FreshLabels.joint k p a) id (fun _ ↦ ()) := by
  intro s t hs ht _
  refine hc a s t (fun h ↦ hs ?_) (fun h ↦ ht ?_) <;> simp [FreshLabels.joint,h]

end

theorem randomized (hl : Hard cubic) (P : Polynomial ℕ) :
    ∃ γ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (γ i)) ∧
      ∀ (i : ℕ) (J : Type) [Fintype J] (p : Bits (dimension i) → J → ℝ) (b : J → ℝ)
        (E : J → NativeTranspose.Interior i) (F : J → NativeCoupled.Test i),
        FreshLabels.Kernel i (reserve i) p b → Compatible i p E F →
        (∀ a, Mixture (NativeLinearHint.signals i) (F a) (P.eval i)) →
        (𝔼 s, ∑ a, p s a * conditional i (E a) (F a) s) ≤ γ i := by
  obtain ⟨γ,hγ,h⟩ := advice hl P
  refine ⟨γ,hγ,?_⟩
  intro i J _ p b E F hp hc hf
  rw [← joint]
  refine h i J Unit _ _ E F (fun _ _ ↦ ()) (FreshLabels.source i hp) ?_ hf (compatible i p E F hc)
  rw [Fintype.card_unit]
  exact pay i _ (FreshLabels.price i hp)

/-- The label may specify the public translation as well as F.
The compatibility equation is automatic for the exact transpose. -/
theorem deterministic (hl : Hard cubic) (P : Polynomial ℕ) :
    ∃ γ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (γ i)) ∧
      ∀ (i : ℕ) (J : Type) [Fintype J],
        Fintype.card J * 2^reserve i ≤ 2^dimension i →
        ∀ (a : Bits (dimension i) → J) (E : J → NativeTranspose.Interior i)
          (F : J → NativeCoupled.Test i),
        (∀ j, PairedCompression.Covers (E j) (F j) a) →
        (∀ j, Mixture (NativeLinearHint.signals i) (F j) (P.eval i)) →
        (𝔼 s, conditional i (E (a s)) (F (a s)) s) ≤ γ i := by
  obtain ⟨γ,hγ,h⟩ := randomized hl P
  refine ⟨γ,hγ,?_⟩
  intro i J _ ht a E F hc hf
  let p : Bits (dimension i) → J → ℝ := fun s j ↦ if a s = j then 1 else 0
  have hp : FreshLabels.Kernel i (reserve i) p (fun _ ↦ 1) := by
    constructor
    · intro s j
      dsimp [p]
      split <;> norm_num
    · intro s
      simp [p]
    · intro s j
      dsimp [p]
      split <;> norm_num
    · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
      exact_mod_cast ht
  have he : Compatible i p E F := by
    intro j s t hs ht'
    simp only [p,ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not] at hs ht'
    exact hc j s t (hs.trans ht'.symm)
  have hh := h i J p (fun _ ↦ 1) E F hp he hf
  simpa only [p,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq] using hh

end FormalProof4FHE.LWE.GSWOneCircular.PairedEntropy
