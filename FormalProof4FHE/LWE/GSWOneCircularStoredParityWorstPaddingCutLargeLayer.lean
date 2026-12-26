import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutLayerSecurity

/-! # A polynomial list of full-layer comparisons suffices for fresh security -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

local notation "Y" => Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)

local notation "r₀" => publicSamples k
local notation "vec" => Recycle.Vec (modulus k) N
local notation "src" => Recycle.Table vec r₀
variable {m : ℕ}

open Disclosure.Selective.Counts (radixSize upWord up_product upMask reducedSignal up_norm
  radix_factor downWord down_up_low digitWeight digit_small up_gates)
open TFHE.NoiseBounds
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "B" => GSWOneCircular.weight k
local notation "w" => (width k - cutoff k)
local notation "lo" => Fin (GSWOneCircular.weight k)
local notation "low" => Fin (publicSamples k) → Fin (dimension k) → Fin (GSWOneCircular.weight k)
local notation "hi" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "auxB" => BatchTranscript Z N M


local notation "T" => ZMod (radixSize k * radixSize k)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "coef" => digitWeight k ∘ GSWMixedStoredView.weight (native k) N r₀
local notation "kind" => shape (native k) N r₀

local notation "Square" => Matrix (Fin N) (Fin N) T
local notation "VectorT" => Fin N → T
local notation "NoiseT" => Edge k → T

local notation "MatE" => Matrix (Edge k) (Edge k) T
local notation "MatA" => Matrix (Edge k) (Fin N) T
local notation "E₀" => Fintype.card (Edge k)

open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled eventually_small)

theorem layer_total (hk : 3 ≤ k) (r : Slots k) (F : System k → Bool) :
    ∑ j ∈ Finset.range (N+1), layerSum k hk r F j =
      bothMean k hk r F - nativeMean k hk r F := by
  simp only [layerSum,modeLayer,Finset.sum_filter]
  rw [Finset.sum_comm,← cut_mode_sum]
  apply Finset.sum_congr rfl
  intro u _
  have hu : modeDegree k u ∈ Finset.range (N+1) := by
    rw [Finset.mem_range,Nat.lt_succ_iff,modeDegree]
    refine le_trans (Finset.sum_le_sum (g := fun _ ↦ 1) fun j _ ↦ ?_) ?_
    · split <;> decide
    simp
  rw [Finset.sum_ite_eq',ite_eq_left hu]

attribute [local irreducible] bothMean nativeMean layerSum

theorem large_layer (hk : 3 ≤ k) (r : Slots k) (F : System k → Bool)
    (hg : 1 < 2 * (bothMean k hk r F - nativeMean k hk r F)) :
    ∃ j ≤ N, 1 < 2 * ((N:ℝ)+1) * layerSum k hk r F j := by
  by_contra! hn
  have hs := Finset.sum_le_sum (s := Finset.range (N+1))
    (fun j hj ↦ hn j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  rw [← Finset.mul_sum,layer_total,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one] at hs
  nlinarith only [hs,mul_lt_mul_of_pos_left hg (by positivity : (0:ℝ) < (N:ℝ)+1)]

theorem large_layer_of_failure (hl : Hard dimension) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∀ P : Polynomial ℕ,
      ∃ᶠ i in atTop, ∃ F : System i → Bool, Builds (systemWires i) {F} (J.eval i) ∧
        ∀ (hk : 3 ≤ i) (r : Slots i), ∃ j ≤ dimension i,
          (P.eval i)^2 < (modeLayer i j).card ∧
          1 < 2 * ((dimension i : ℝ)+1) * layerSum i hk r F j := by
  obtain ⟨J,hJ⟩ := mode_tail_of_failure hl hn
  obtain ⟨δ,hδ,hd⟩ := hJ 0
  obtain ⟨ε,hε,he⟩ := layer_secure hl J
  refine ⟨J,fun P ↦ ?_⟩
  apply (hd.and_eventually (he.and ((eventually_small (negligible_ofReal_add hδ hδ)).and
    (eventually_small (scaled ((1+1)*(size+1)*P) hε))))).mono
  rintro i ⟨⟨F,hF,hg⟩,hu,ht,hp⟩
  refine ⟨F,hF,?_⟩
  intro hk r
  have ha := hg hk r ∅ (Nat.zero_le _)
  simp only [modeTail,Finset.compl_empty,cut_mode_sum] at ha
  obtain ⟨j,hj,hs⟩ := large_layer i hk r F (by linarith only [ha,ht])
  refine ⟨j,hj,?_,hs⟩
  by_contra! hc
  have hb := hu hk r F j hF
  have hv : 0 ≤ ε i := by
    by_contra! hz
    have hx := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg ((modeLayer i j).card : ℝ)) hz.le
    have hy := (le_abs_self _).trans (hb.trans hx)
    exact hs.not_ge ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hy).trans zero_le_one)
  have hm : Real.sqrt (modeLayer i j).card ≤ ((P.eval i : ℕ) : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨Nat.cast_nonneg _,by exact_mod_cast hc⟩
  have hx := mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    (hb.trans (mul_le_mul_of_nonneg_right hm hv))) (by positivity : (0:ℝ) ≤ 2*((dimension i:ℝ)+1))
  simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,size_eq,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hp
  simp only [dimension,Nat.cast_mul,Nat.cast_one] at hs hx
  linarith only [hs,hx,hp]

theorem circular_of_large_layers (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∃ P : Polynomial ℕ,
      ∀ᶠ i in atTop, ∀ F : System i → Bool, Builds (systemWires i) {F} (J.eval i) →
        ∃ (hk : 3 ≤ i) (r : Slots i), ∀ j ≤ dimension i,
          (P.eval i)^2 < (modeLayer i j).card →
          2 * ((dimension i : ℝ)+1) * layerSum i hk r F j ≤ 1) :
    Circular := by
  by_contra hn
  obtain ⟨J,hJ⟩ := large_layer_of_failure hl hn
  obtain ⟨P,hP⟩ := h J
  obtain ⟨i,⟨F,hF,hg⟩,ht⟩ := ((hJ P).and_eventually hP).exists
  obtain ⟨hk,r,hr⟩ := ht F hF
  obtain ⟨j,hj,hc,ha⟩ := hg hk r
  exact ha.not_ge (hr j hj hc)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
