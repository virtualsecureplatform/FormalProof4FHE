import FormalProof4FHE.LWE.GSWOneCircularWordBudgetColumn

/-! # Adaptive word queries on the original fresh key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WordBudget
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open Finset
open WordDither (Ready Local)
open NativeWord (ones select)

/-! ## Uniform bounds after restoring all affected columns -/

section

variable (k : ℕ)
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "W" => width k

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open NativePublic (run)
local notation "q" => modulus k
local notation "R" => wideRadius k
local notation "t" => retries k

local notation "Hfee" => (1/2:ℝ)^k
local notation "Tfee" => HelperEntropy.charge k

local notation "κ" => k+1

local notation "bill" => (M:ℝ)*(2*(Tfee + (Tfee + Hfee)))
local notation "F" => HelperEntropy.Observation k → ProbComp Bool
local notation "Sel" => Fin (words k) ↪ Fin (dimension k)

noncomputable def error := bill + Hfee

theorem charge_nonneg : 0 ≤ Tfee := by
  unfold HelperEntropy.charge Reduction.loss
  positivity

/-- This is uniform in the whole shift, observer and choice of active rows.
A shift confined to some controls needs the condition only there. -/
theorem individual (hk : 2^15 ≤ κ) (s : Ks) (Z : Obs) (f : F)
    (hf : words k ≤ (ones s).card → ∀ j, NativeParity.offset s Z j ≠ 0 →
      ∃ e : Sel, (∀ i, s (e i) = true) ∧ Local (budget k) j e f) :
    |run (fresh k) s Z f - run (fresh k) s 0 f| ≤ bill + weight k s := by
  have hp := charge_nonneg k
  by_cases hh : words k ≤ (ones s).card
  · have hr := fits k hk
    have hb := shift_bound k
    have ht : depth k - 1 + 1 = depth k := Nat.sub_add_cancel hr.1
    refine le_add_of_le_of_nonneg ?_ (weight_nonneg k s)
    apply NativeWord.batch_of_accurate (u := words k) (r := depth k-1) R t
      (δ := Tfee + Hfee) (by positivity) (ht.symm ▸ hb)
    intro j hj
    obtain ⟨e,he,hm⟩ := hf hh j hj
    exact ⟨e,he,WordDither.accurate R t (show q = 2^W by unfold modulus; rfl)
      hb hr s j e he f hm⟩
  have h1 := NativeParity.run_range (fresh k) s Z f
  have h0 := NativeParity.run_range (fresh k) s 0 f
  refine le_add_of_nonneg_of_le (by positivity) (le_trans ?_ (short k s (lt_of_not_ge hh)))
  exact abs_sub_le_iff.mpr ⟨by linarith [h1.2,h0.1],by linarith [h0.2,h1.1]⟩

theorem average (hk : 2^15 ≤ κ) (Z : Ks → Obs) (f : Ks → F)
    (hf : ∀ s, words k ≤ (ones s).card → ∀ j, NativeParity.offset s (Z s) j ≠ 0 →
      ∃ e : Sel, (∀ i, s (e i) = true) ∧ Local (budget k) j e (f s)) :
    (𝔼 s, |run (fresh k) s (Z s) (f s) - run (fresh k) s 0 (f s)|) ≤ error k := by
  refine (Finset.expect_le_expect fun s _ ↦ individual k hk _ _ _ (hf s)).trans ?_
  rw [expect_add_distrib,expect_const univ_nonempty]
  exact add_le_add le_rfl (bound k)

theorem error_small : negligible (fun k ↦ ENNReal.ofReal (error k)) := by
  have ht := DiscreteGaussianTail.half_pow_negligible
  have hc := HelperEntropy.charge_small
  have hu := negligible_ofReal_add hc (negligible_ofReal_add hc ht)
  have hh := scaled rowPolynomial (negligible_ofReal_add hu hu)
  simpa only [error,rowPolynomial_eval,← two_mul] using negligible_ofReal_add hh ht

end

/-! ## Statistical security for adaptive queries to mask words -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "mark" => stamp (native k) (publicSamples k)

local notation "q" => modulus k

local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
open NativeParity (Control conditional control_of_offset)

local notation "κ" => k+1

theorem words_pos (hk : 1 ≤ k) : 0 < words k := by
  unfold words
  apply Nat.sub_pos_of_lt
  exact Nat.pow_lt_pow_right (by omega) (by decide)

def Admits (D : Ks → offer) :=
  ∀ s, words k ≤ (ones s).card → ∀ j, Control k j → Split (budget k) j (rawTest (D s))

theorem finite (hk : 2^15 ≤ κ) (D : Ks → offer) (hd : Admits k D) :
    conditional k D ≤ error k := by
  apply average k hk mark (fun s ↦ rawTest (D s))
  intro s hs j hj
  obtain ⟨e,he⟩ := select s hs
  exact ⟨e,he,(hd s hs j (control_of_offset k s j hj)).local_form
    (words_pos k (by norm_num at hk; omega)) e⟩

theorem conditional_secure (D : ∀ i, NativeWord.Informed i)
    (hd : ∀ᶠ i in atTop, Admits i (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (conditional i (D i))) := by
  refine negligible_of_eventuallyLE ?_ error_small
  filter_upwards [hd,eventually_ge_atTop (2^15)] with i hi hk
  exact ENNReal.ofReal_le_ofReal (finite i (hk.trans (Nat.le_succ _)) _ hi)

theorem original (D : ∀ i, ViewObserver i)
    (hd : ∀ᶠ i in atTop, ∀ j, Control i j → Split (budget i) j
      (liftObserver (native i) (dimension i) (publicSamples i) (D i))) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (NativeParity.advantage_le i (D i)))
    (conditional_secure _ ?_)
  filter_upwards [hd] with i hi
  exact fun _ _ ↦ hi

/-- Fix all other masks and every response. Then each answer concerns a
single mask word in column j, chosen adaptively with repeated visits. -/
def Queries (D : offer) :=
  ∀ j, Control k j → ∀ X, WordRectangle.Reads N (ZMod q) (budget k)
    (fun v ↦ NativeParity.accept (rawTest D) (fill j X v))

theorem adaptive (D : ∀ i, ViewObserver i)
    (hd : ∀ᶠ i in atTop, Queries i (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply original D
  filter_upwards [hd] with i hi
  exact fun j hj X ↦ (hi j hj X).form

end

end FormalProof4FHE.LWE.GSWOneCircular.WordBudget
