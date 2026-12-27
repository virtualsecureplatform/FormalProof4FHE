import FormalProof4FHE.LWE.GSWOneCircularPairedCouplingReplacement

/-! # Two conditional collision bounds for a translated transpose -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PairedCoupling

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
open PairedEntropy (Independent fee root Describes volume)
open PrecisionGates (twoWidths twoWidths_fits)

/-! ## Marginals under public and hidden labels -/

section

variable (k : ℕ)
local notation "N" => dimension k
variable {d : ℕ}
local notation "Q" => modulus k
local notation "Ks" => Bits (dimension k)
local notation "Box" => NativeTranspose.Interior k
local notation "Test" => NativeCoupled.Test k
local notation "Wires" => NativeCoupled.joint (batch (modulus k) (dimension k)
  ((dimension k+1)*count k) (width k))
local notation "Law" => NativeCoupled.sample (medium k)
local notation "half" k:arg => (1/2:ℝ)^k
local notation "Weights" => Bits (dimension k) → ℝ

variable {J L : Type} [Fintype J] [Fintype L]
local notation "Dist" => J → L → Bits (dimension k) → Bits (dimension k) → ℝ

noncomputable def left (μ : Dist) (a : J) (s : Ks) := ∑ i, ∑ t, μ a i s t
noncomputable def right (μ : Dist) (p : J × L) := second (μ p.1 p.2)

noncomputable def error (μ : Dist) (E : J → Box) (F : J → Test) :=
  ∑ a, ∑ i, ∑ s, ∑ t, μ a i s t * |Law (E a) (F a) s t - uniform (E a) (F a)|

noncomputable def firstGap (μ : Dist) (E : J → Box) (F : J → Test) :=
  ∑ a, ∑ i, ∑ s, ∑ t, μ a i s t *
    |Law (E a) (F a) s t - 𝔼 u, Law (E a) (F a) s u|

noncomputable def secondGap (ν : J → Weights) (E : J → Box) (F : J → Test) :=
  ∑ a, ∑ s, ν a s * |(𝔼 u, Law (E a) (F a) s u) - uniform (E a) (F a)|

theorem split (μ : Dist) (hμ : ∀ a i s t, 0 ≤ μ a i s t) (E : J → Box) (F : J → Test) :
    error k μ E F ≤ firstGap k μ E F + secondGap k (left k μ) E F := by
  unfold error firstGap secondGap left
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (f := fun s i ↦ ∑ t, μ a i s t *
    |(𝔼 u, Law (E a) (F a) s u) - uniform (E a) (F a)|)]
  simp only [← Finset.sum_add_distrib,← mul_add]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun s _ ↦
    Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (hμ a i s t)

omit [Fintype L] in
theorem total (d : ℕ) (ν : J → Weights) (b : J → ℝ) (h : Source k ν b)
    (cost : ℝ) :
    (∑ a, ((∑ s, ν a s) * cost + root d Q 1 (ν a))) ≤
      cost + Real.sqrt ((∑ a, b a) * (volume N d Q 1:ℝ)) := by
  rw [Finset.sum_add_distrib,← Finset.sum_mul,h.normalized,one_mul]
  exact add_le_add le_rfl (FreshEntropy.sum_root (fun a ↦ ∑ s, ν a s) (fun a ↦ ∑ s, ν a s ^ 2)
    b (volume N d Q 1:ℝ)
    (fun a ↦ Finset.sum_nonneg fun s _ ↦ h.nonneg a s) h.positive (by positivity)
    h.normalized h.collision)

variable {p : ℕ} {ε δ : ℝ}

theorem first_bound (hd : d ≤ cubic k) (h : Close k d p ε)
    (μ : Dist) (hμ : ∀ a i s t, 0 ≤ μ a i s t)
    (b : J × L → ℝ) (hs : Source k (right k μ) b)
    (E : J → Box) (F : J → Test) (hf : ∀ a, Mixture Wires (F a) p)
    (hc : ∀ a i, Constant k (μ a i) (E a) (F a)) :
    firstGap k μ E F ≤ fee k ε + Real.sqrt ((∑ a, b a) * (volume N d Q 1:ℝ)) := by
  refine le_trans ?_ (total k d (right k μ) b hs (fee k ε))
  rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun i _ ↦
    joint k hd h (E a) (F a) (hf a) (μ a i) (hμ a i) (hc a i)

omit [Fintype L] in
theorem second_bound (hd : d ≤ cubic k) (h : Close k d p ε) (hi : Independent k p δ)
    (ν : J → Weights) (b : J → ℝ) (hs : Source k ν b)
    (E : J → Box) (F : J → Test) (hf : ∀ a, Mixture Wires (F a) p) :
    secondGap k ν E F ≤ (fee k ε + δ) + Real.sqrt ((∑ a, b a) * (volume N d Q 1:ℝ)) := by
  refine le_trans ?_ (total k d ν b hs (fee k ε + δ))
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hh := to_independent k hd h (E a) (F a) (hf a) (ν a) (hs.nonneg a)
  rw [mul_add,add_right_comm]
  refine le_trans ?_ (add_le_add hh le_rfl)
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    ((abs_sub_le _ _ _).trans (add_le_add le_rfl (hi (E a) (F a) (hf a)))) (hs.nonneg a s)

def reserve (r : ℕ) := FreshEntropy.reserve k r + width k * r

omit [Fintype L] in
theorem pay (b : J → ℝ) (hb : (∑ a, b a) ≤ half (reserve k d)) :
    Real.sqrt ((∑ a, b a) * (volume N d Q 1:ℝ)) ≤ half k := by
  have he : Q^d = 2^(width k * d) := by
    rw [show Q = 2^width k by unfold modulus; rfl,← pow_mul]
  rw [volume,one_mul,Nat.cast_mul,he,← mul_assoc,mul_right_comm,
    Nat.cast_pow (2:ℕ),Nat.cast_ofNat,Finset.sum_mul]
  apply FreshEntropy.pay
  rw [← Finset.sum_mul]
  rw [reserve,pow_add,div_pow (1:ℝ) 2 (width k * d),one_pow,mul_one_div] at hb
  exact (le_div_iff₀ (by positivity)).mp hb

/-- The first collision bound conditions on a alone. Only the second
needs to condition also on the hidden description i of the correction. -/
theorem finite (hd : d ≤ cubic k) (h : Close k d p ε) (hi : Independent k p δ)
    (μ : Dist) (hμ : ∀ a i s t, 0 ≤ μ a i s t)
    (b : J → ℝ) (c : J × L → ℝ)
    (hs : Source k (left k μ) b) (ht : Source k (right k μ) c)
    (hb : (∑ a, b a) ≤ half (reserve k d)) (hc : (∑ a, c a) ≤ half (reserve k d))
    (E : J → Box) (F : J → Test) (hf : ∀ a, Mixture Wires (F a) p)
    (he : ∀ a i, Constant k (μ a i) (E a) (F a)) :
    error k μ E F ≤ fee k ε + (fee k ε + δ) + 2 * half k := by
  rw [two_mul,add_add_add_comm]
  exact (split k μ hμ E F).trans (add_le_add
    ((first_bound k hd h μ hμ c ht E F hf he).trans (add_le_add le_rfl (pay k c hc)))
    ((second_bound k hd h hi (left k μ) b hs E F hf).trans (add_le_add le_rfl (pay k b hb))))

end

/-! ## Uniform reduction to ordinary LWE at a smaller dimension -/

section

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open NativeCoupled (samples length_eq)
open PairedConditional (loss loss_small)
open Tangent.Clique.Direct.MaskCell.Block.Dimension (raise_dimension)
open PairedRows (circuitCost SingleBound)
open PairedSecurity (expansion_small compile expand mean_bound)
open NativeExtend (hash_small)
open NativeResize (liftTest)
open StoredParity.Circuit.Correction.Affine.Lossy.Gates (dotCost rowCost)

theorem single (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i) (hl : Hard dims) (L P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i m, m ≤ L.eval i →
        SingleBound (innerNoise i) (dims i) m (width i) (P.eval i) (ε i) := by
  obtain ⟨ε,he,h⟩ := NativeBlock.short_secure dims hl (NativeExtend.overhead L P) 1
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add (expansion_small L) (hash_small L))
    (negligible_ofReal_add he (hash_small L)),?_⟩
  intro i m hm F hf
  have hs := h i Unit (by simp) (fun _ ↦ ()) (fun _ ↦ liftTest 1 (innerNoise i) F)
    (fun _ ↦ compile i (hd i) L P hm hf)
  refine (mean_bound i F).trans ((Finset.expect_le_expect
    (s := Finset.univ) (fun s _ ↦ expand i (hd i) L hm F s)).trans ?_)
  simp only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add le_rfl (add_le_add hs le_rfl)

theorem cost_le {n d D m w : ℕ} (h : d ≤ D) :
    circuitCost n d m w ≤ circuitCost n D m w := by
  unfold circuitCost PairedRows.sideCost PairedRows.vectorBudget PairedRows.entryBudget
    PairedRows.rowBudget rowCost dotCost
  gcongr

theorem error_le {n d D m r t p : ℕ} (h : d ≤ D) :
    PairedCompression.errorCost n d m r t p ≤ PairedCompression.errorCost n D m r t p := by
  unfold PairedCompression.errorCost Reduction.loss
  dsimp only
  gcongr

theorem reduce {q n d D m w b : ℕ} [NeZero q] (hd : d ≤ D) {δ : ℝ} (χ : ProbComp (ZMod q)) {l : ℕ}
    (h : SingleBound χ d l w (circuitCost n D m w + b) δ) :
    SingleBound χ d l w (circuitCost n d m w + b) δ := by
  intro F hf
  obtain ⟨I,hI,p,f,hp,hs,hg,he⟩ := hf
  exact h F ⟨I,hI,p,f,hp,hs,fun i ↦ (hg i).budget (Nat.add_le_add_right (cost_le hd) _),he⟩

theorem close (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i) (hl : Hard dims)
    (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i, dims i ≤ cubic i → Close i (dims i) (P.eval i) (ε i) := by
  obtain ⟨δ,hδ,hh⟩ := single dims hd hl samples (price+P)
  have ht := scaled size hδ
  refine ⟨fun i ↦ ((dimension i:ℝ) * δ i + (dimension i:ℝ) * δ i) + loss i,?_,?_⟩
  · simpa only [size_eq] using negligible_ofReal_add (negligible_ofReal_add ht ht) loss_small
  intro i hq E F hf s t
  have h := hh i
  rw [length_eq,Polynomial.eval_add,price_eval] at h
  exact (PairedAverage.compare_sample
    (show modulus i = 2^width i by unfold modulus; rfl) (innerNoise i)
    (radius i) (retries i) (innerRadius i) E F (inner_bound i) hf
    (reduce hq _ (h _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ (hd i)))))
    (reduce hq _ (h _ le_rfl)) s t).trans (add_le_add le_rfl (error_le hq))

theorem independent (hd : Hard dimension) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i, Independent i (P.eval i) (δ i) := by
  obtain ⟨δ,hδ,h⟩ := NativeCoupled.accurate hd (NativeCoupled.polynomial P)
  exact ⟨_,negligible_ofReal_add hδ hδ,fun i E F hf ↦
    NativeCoupled.finite i E F (h i) (NativeCoupled.two_sides i P E F hf)⟩

end

/-! ## Correlated binary keys on public transposed masks -/

section

variable (k : ℕ)
variable {d : ℕ}
local notation "Box" => NativeTranspose.Interior k
local notation "Test" => NativeCoupled.Test k
local notation "Wires" => NativeCoupled.joint (batch (modulus k) (dimension k)
  ((dimension k+1)*count k) (width k))
local notation "half" k:arg => (1/2:ℝ)^k
local notation "Pair" => Bits (dimension k) → Bits (dimension k) → ℝ

variable (d) in
/-- The observer knows a. The index i is used only in the proof to
describe the correction on the first key. Both can be randomized. -/
def Secure (p : ℕ) (γ : ℝ) :=
  ∀ (J L : Type) [Fintype J] [Fintype L] (μ : J → L → Pair),
    (∀ a i s t, 0 ≤ μ a i s t) →
    ∀ (b : J → ℝ) (c : J × L → ℝ),
    Source k (left k μ) b → Source k (right k μ) c →
    (∑ a, b a) ≤ half (reserve k d) → (∑ a, c a) ≤ half (reserve k d) →
    ∀ (E : J → Box) (F : J → Test), (∀ a, Mixture Wires (F a) p) →
    (∀ a i, Constant k (μ a i) (E a) (F a)) → error k μ E F ≤ γ

end

open Tangent.Clique.Direct.MaskCell.Block.Dimension (raise_dimension)

theorem security (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i) (hl : Hard dims)
    (P : Polynomial ℕ) :
    ∃ γ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (γ i)) ∧
      ∀ i, dims i ≤ cubic i → Secure i (dims i) (P.eval i) (γ i) := by
  obtain ⟨ε,hε,h⟩ := close dims hd hl P
  obtain ⟨δ,hδ,hi⟩ := independent (raise_dimension hd hl) P
  refine ⟨_,PairedEntropy.small hε hδ,?_⟩
  intro i hr J L _ _ μ hμ b c hs ht hb hc E F hf he
  exact finite i hr (h i hr) (hi i) μ hμ b c hs ht hb hc E F hf he

theorem two_widths (hl : Hard twoWidths) (P : Polynomial ℕ) :
    ∃ γ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (γ i)) ∧
      ∀ᶠ i in atTop, Secure i (twoWidths i) (P.eval i) (γ i) := by
  obtain ⟨γ,hγ,h⟩ := security twoWidths twoWidths_fits hl P
  refine ⟨γ,hγ,?_⟩
  filter_upwards [eventually_ge_atTop 1] with i hi
  apply h
  rw [twoWidths,cubic,pow_succ _ 2,mul_comm 2]
  exact Nat.mul_le_mul_left _ (by omega)

end FormalProof4FHE.LWE.GSWOneCircular.PairedCoupling
