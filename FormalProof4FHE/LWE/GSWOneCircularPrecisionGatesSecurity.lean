import FormalProof4FHE.LWE.GSWOneCircularPrecisionGatesGraph

/-! # Security for stored observers with a sparse set of heavily read pairs -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.PrecisionGates
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix
  (atRoot smaller square_bound poly_mono index_negligible)
open NativeBlock (Price Apart Consistent shortfall)
open NativeInterior (outside outside_fixed outside_offset tagged)
open NativeMeasure (law real_law zero_law)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Switch.Slice.Partial.Graph.Gates (independent)
open Tangent.Clique.Direct.Reorder.Block.Fixed

open Switch.Slice (whole)
open PrecisionBudget (Uses Thin limit)
open NativeParity (offset offset_run)
open NativePublic (run)
open NativePatch (patch)
open StoredParity.Circuit.Correction

/-! ## Restoring just the internal products of the chosen block -/

section

variable (k : ℕ)
local notation "W" => width k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "q" => modulus k
local notation "Col" => Fin (count k)
local notation "Cells" => Finset (Fin (dimension k))
local notation "view" => StoredParity.Circuit.View k
local notation "Choice" => Bits (dimension k) → Finset (Fin (dimension k))
local notation "VSet" => Positions (dimension k) (width k)
local notation "B" => PrecisionBudget.limit k
local notation "rawTest" f:arg => liftObserver (native k) (dimension k) (publicSamples k) f

local notation "Test" => HelperEntropy.Observation k → ProbComp Bool
local notation "R" => wideRadius k
local notation "t" => retries k

def projected (T : Choice) (d : offer) (s : Ks) : Test :=
  NativePublic.shift (0,offset s (outside k T s)) (rawTest d)

theorem error_eq (T : Choice) (d : offer) :
    NativeInterior.error k T d =
      𝔼 s, |run (fresh k) s (patch k (T s) (binaryEmbed s)) (projected k T d s) -
        run (fresh k) s 0 (projected k T d s)| := by
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [law,law,offset_run,offset_run (fresh k) s (outside k T s),outside_offset,
    offset_run (fresh k) s (patch k (T s) (binaryEmbed s))]
  simp only [run,projected,NativePublic.shift,add_zero,add_assoc,Prod.mk_add_mk]
  rw [add_comm (offset s (outside k T s))]

theorem low_read (A : Cells) (V : VSet) (ha : Avoids k A V) (s : Ks)
    (c : Col) (h : offset s (patch k A (binaryEmbed s)) c ≠ 0)
    (f : view → Bool) (hf : reads g pub f V) :
    Thin W B c (rawTest (fun X ↦ pure (f X))) := by
  obtain ⟨u,z,hc,hu⟩ := active_tag k A V ha s c h
  have hh : (atPair V u).card < B := by simpa [heavy] using hu
  refine ⟨atPair V u,hh,?_⟩
  intro X Y hy hx hv
  apply congrArg (fun b ↦ (pure b : ProbComp Bool))
  exact hf c u z hc X Y hy hx (fun l i hi ↦ hv l i (by simp [atPair,hi]))

theorem internal_bound (hk : 4 ≤ k) (T : Choice) (V : VSet) (ha : ∀ s, Avoids k (T s) V)
    (f : view → Bool) (hf : reads g pub f V) :
    NativeInterior.error k T (fun X ↦ pure (f X)) ≤ PrecisionBudget.charge k := by
  rw [error_eq]
  refine PrecisionBudget.many R t (show q = 2^W by unfold modulus; rfl)
    (PrecisionBudget.span_lt k) (PrecisionBudget.fits k hk)
    (fun s ↦ patch k (T s) (binaryEmbed s)) (projected k T (fun X ↦ pure (f X))) ?_
  intro s _ c hc
  exact (low_read k (T s) V (ha s) s c hc f hf).shift _

end

/-! ## A gate bound from the bit allowance and binary LWE -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "view" => StoredParity.Circuit.View k
local notation "Cost" P:arg => Polynomial.eval k (queryPoly P)

theorem reads_bound (hk : 4 ≤ k) (P : Polynomial ℕ) {d : ℕ} {δ : ℝ}
    (hp : Price k (fresh k) d (Cost P) 1 δ) (hδ : 0 ≤ δ)
    (f : view → Bool) (hf : Mixture S (fun x ↦ pure (f x)) (P.eval k)) (hr : Reads k d f) :
    advantage g N pub (fresh k) (fun X ↦ pure (f X)) ≤ PrecisionBudget.charge k + δ + δ := by
  obtain ⟨A,V,hd,ha,hf'⟩ := hr
  have hu := NativeSize.comparison k P hp hδ _ hf (fun _ ↦ A) (fun _ _ _ ↦ rfl)
  have hz : shortfall k d A = 0 := ite_eq_right (not_lt.mpr hd)
  simp only [hz,Finset.expect_const Finset.univ_nonempty,add_zero] at hu
  exact hu.trans (add_le_add (add_le_add (internal_bound k hk (fun _ ↦ A) V
    (fun _ ↦ ha) f hf') le_rfl) le_rfl)

theorem sparse (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d) (P : Polynomial ℕ)
    (f : ∀ i, StoredParity.Circuit.View i → Bool) (hf : Circuit.Gates f P)
    (hr : ∀ᶠ i in atTop, Reads i (d (atRoot i)) (f i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (Circuit.observe f i))) := by
  obtain ⟨ε,he,h⟩ := NativeScale.pricing d hd hl (queryPoly P) 1
  have hf' := small_pure hf
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add PrecisionBudget.charge_small he) he)
  filter_upwards [hr,h,eventually_ge_atTop 4] with i hi hi' hk
  rw [Polynomial.eval_one] at hi'
  exact ENNReal.ofReal_le_ofReal (reads_bound i hk P hi'.2 hi'.1 _ (hf' i) hi)

theorem gates (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d) (P : Polynomial ℕ)
    (f : ∀ i, ViewObserver i) (hf : Small f P)
    (h : ∀ᶠ i in atTop, Limit i (d (atRoot i)) (P.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  obtain ⟨u,hu,hadv⟩ := choose_observer f hf
  refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (hadv i)) (sparse d hd hl P u hu ?_)
  filter_upwards [h] with i hi
  exact read_of_limit i (hu i) hi

end

end FormalProof4FHE.LWE.GSWOneCircular.PrecisionGates
