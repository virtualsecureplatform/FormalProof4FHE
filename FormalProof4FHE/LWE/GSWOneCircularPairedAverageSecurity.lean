import FormalProof4FHE.LWE.GSWOneCircularPairedAverageExperiment

/-! # Fresh GSW security from an averaged comparison -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PairedAverage

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open PairedCompression
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.Reorder.Block (cubic fits)
open NativeExtend (medium)
open NativeLinearHint (offset)

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open PairedSecurity (innerNoise innerRadius inner_bound price price_eval cost_small)
open NativeCoupled (samples length_eq common uniform)
open NativeLinearHint (Efficient test)
open Tangent.Clique.Direct.MaskCell.Block.Dimension (raise_dimension)
open StoredParity.Circuit (Circular)
variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => cubic k
local notation "q" => modulus k
local notation "E" => NativeTranspose.Interior k
local notation "Test" => NativeCoupled.Test k
local notation "Cost" i:arg f:arg => advantage (native i) (dimension i) (publicSamples i)
  (fresh i) (f i)

/-! ## The projected comparison for arbitrary polynomial-size tests -/

noncomputable def response (Z : E) (F : Test) :=
  profile D (innerNoise k) (medium k) Z F

noncomputable def gap (Z : E) (F : Test) := discrepancy (response k Z F)

theorem room : q^D * 2^(2*k) ≤ 2^N := by
  have hn : N = 2*(k+1)^5 := by
    rw [← size_eq]
    simp only [size,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  rw [hn,show q = 2^((k+1)^2) by unfold modulus; rfl,cubic,← pow_mul,← pow_add]
  refine Nat.pow_le_pow_right (by decide) ?_
  have h₂ : (k+1)^2 ≤ (k+1)^5 :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 2 ≤ 5)
  have hi : 2*k ≤ (k+1)^2 := by nlinarith
  rw [← pow_add,show 2+3 = 5 from rfl]
  omega

theorem matched (hl : Hard cubic) (P : Polynomial ℕ)
    (Z : ∀ i, NativeTranspose.Interior i) (F : ∀ i, NativeCoupled.Test i)
    (hf : Efficient F P) :
    negligible (fun i ↦ ENNReal.ofReal
      |abs (common i (Z i) (F i) - NativeCoupled.independent i (Z i) (F i)) -
        gap i (Z i) (F i)|) := by
  obtain ⟨δ,hδ,hd⟩ := PairedSecurity.single hl samples (price+P)
  have hr := negligible_ofReal_add (scaled size hδ) (scaled size hδ)
  refine negligible_of_le ?_ (negligible_ofReal_add (negligible_ofReal_add hr cost_small) hr)
  intro i
  have h := hd i
  rw [length_eq,Polynomial.eval_add,price_eval] at h
  apply ENNReal.ofReal_le_ofReal
  simp only [size_eq]
  exact finite i (show modulus i = 2^width i by unfold modulus; rfl)
    (innerNoise i) (radius i) (retries i) (innerRadius i) (Z i) (F i) (inner_bound i)
    (room i) (hf i) (h _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ (fits i)))) (h _ le_rfl)

theorem comparison (hl : Hard cubic) (P : Polynomial ℕ)
    (Z : ∀ i, NativeTranspose.Interior i) (F : ∀ i, NativeCoupled.Test i)
    (hf : Efficient F P) :
    negligible (fun i ↦ ENNReal.ofReal
      |abs (common i (Z i) (F i) - uniform (Z i) (F i)) - gap i (Z i) (F i)|) := by
  refine negligible_of_le ?_ (negligible_ofReal_add
    (NativeCoupled.public_independent (raise_dimension fits hl) P Z F hf)
    (matched hl P Z F hf))
  intro i
  refine ENNReal.ofReal_le_ofReal ((abs_sub_le _ _ _).trans (add_le_add ?_ le_rfl))
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left]

theorem equivalent {f g : ℕ → ℝ} (h : negligible (fun i ↦ ENNReal.ofReal |f i - g i|)) :
    negligible (fun i ↦ ENNReal.ofReal (f i)) ↔ negligible (fun i ↦ ENNReal.ofReal (g i)) := by
  constructor
  · intro hf
    refine negligible_of_le ?_ (negligible_ofReal_add h hf)
    intro i
    apply ENNReal.ofReal_le_ofReal
    rw [abs_sub_comm]
    exact sub_le_iff_le_add.mp (le_abs_self _)
  intro hg
  refine negligible_of_le ?_ (negligible_ofReal_add h hg)
  exact fun i ↦ ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp (le_abs_self _))

theorem paired_iff (hl : Hard cubic) (P : Polynomial ℕ)
    (Z : ∀ i, NativeTranspose.Interior i) (F : ∀ i, NativeCoupled.Test i)
    (hf : Efficient F P) :
    negligible (fun i ↦ ENNReal.ofReal |common i (Z i) (F i) - uniform (Z i) (F i)|) ↔
    negligible (fun i ↦ ENNReal.ofReal (gap i (Z i) (F i))) :=
  equivalent (comparison hl P Z F hf)

/-- The uniform matrix, the projection and the binary source are the only
remaining inputs. This equivalence imposes no extra condition on the observer. -/
theorem circular_iff (hl : Hard cubic) :
    Circular ↔ ∀ (P : Polynomial ℕ) (f : ∀ i, ViewObserver i), Small f P →
      negligible (fun i ↦ ENNReal.ofReal (gap i (offset i) (test i (f i)))) := by
  rw [NativeSplitHint.circular_iff (raise_dimension fits hl)]
  exact forall_congr' fun P ↦ forall_congr' fun f ↦ forall_congr' fun hf ↦
    paired_iff hl _ offset _ (NativeLinearHint.efficient P f hf)

/-! ## Security from approximation on the independent distribution -/

def Admits
    (Z : ∀ i, NativeTranspose.Interior i) (F : ∀ i, NativeCoupled.Test i) :=
  ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
    ∀ᶠ i in atTop, Sandwich i (ε i) (response i (Z i) (F i))

theorem of_description
    (Z : ∀ i, NativeTranspose.Interior i) (F : ∀ i, NativeCoupled.Test i)
    (h : PairedSecurity.Available Z F) : Admits Z F := by
  refine ⟨fun _ ↦ 0,by simp only [ENNReal.ofReal_zero]; exact negligible_zero,?_⟩
  filter_upwards [h,eventually_ge_atTop 17] with i hi hk
  obtain ⟨L,inst,z,hz,hc⟩ := hi
  exact of_controlled (controlled_of_labels _ _ _ _ z hc (enough hk hz))

theorem of_charge
    (Z : ∀ i, NativeTranspose.Interior i) (F : ∀ i, NativeCoupled.Test i)
    (h : ∀ᶠ i in atTop, Light i (response i (Z i) (F i))) : Admits Z F := by
  refine ⟨fun _ ↦ 0,by simp only [ENNReal.ofReal_zero]; exact negligible_zero,?_⟩
  exact h.mono fun _ hi ↦ of_controlled (controlled_of_light hi)

theorem negligible_gap
    (Z : ∀ i, NativeTranspose.Interior i) (F : ∀ i, NativeCoupled.Test i)
    (h : Admits Z F) :
    negligible (fun i ↦ ENNReal.ofReal (gap i (Z i) (F i))) := by
  obtain ⟨ε,he,hh⟩ := h
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible he)
  filter_upwards [hh] with i hi
  exact ENNReal.ofReal_le_ofReal (sandwich hi)

theorem secure (hl : Hard cubic) (P : Polynomial ℕ)
    (Z : ∀ i, NativeTranspose.Interior i) (F : ∀ i, NativeCoupled.Test i)
    (hf : Efficient F P) (h : Admits Z F) :
    negligible (fun i ↦ ENNReal.ofReal |common i (Z i) (F i) - uniform (Z i) (F i)|) :=
  (paired_iff hl P Z F hf).mpr (negligible_gap Z F h)

/-- Security of the original stored key including the same-key public rows.
Only the upper and lower functions enter the extra hypothesis. -/
theorem original (hl : Hard cubic) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i) (hf : Small f P)
    (h : Admits offset (fun i ↦ test i (f i))) :
    negligible (fun i ↦ ENNReal.ofReal (Cost i f)) :=
  NativeSplitHint.original (raise_dimension fits hl) P f hf
    (secure hl _ offset _ (NativeLinearHint.efficient P f hf) h)

end FormalProof4FHE.LWE.GSWOneCircular.PairedAverage
