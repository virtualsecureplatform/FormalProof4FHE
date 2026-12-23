import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleObstruction

/-! # Predicting one bit after a difference of two paths -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "W" => (2 : ZMod (modulus k)) ^ cutoff k


local notation "E" => allBits k
local notation "sig" => Triangle.signal (q := modulus k) 0
local notation "V" => Vertices k
local notation "Piv" => Edges k

local notation "I" => Fin (dimension k)
local notation "entry" => Orbit.scalar (allBits k)

local notation "J" => Triangle.Index (dimension k)


attribute [local instance] dim_ne
local notation "T" => direction k
local notation "nSq" => (dimension k * dimension k : ℕ)

open IntervalCover.Circuit IntervalCover.Circuit.Gates.Validation
open IntervalCover.Circuit.Gates.Decode
variable (D : ViewObserver k)

local notation "μ" => path (direction k) (duration.eval k)
variable (i : Fin (dimension k)) (idx : ∀ j, Fin (dimension j)) (O : ∀ j, ViewObserver j)
    (hl : Hard dimension) (B : Polynomial ℕ) (ho : Small O B)

noncomputable def bitBias (z : Piv) := forecast k i (alter k z D) - 1/2

theorem bit_zero : bitBias k D i 0 = forecast k i D - 1/2 := by
  rw [bitBias,calibration,calibration,alter,read_moved]
  simp [Prod.mk_zero_zero]

noncomputable def pairBias :=
  expectation μ fun u ↦ expectation μ fun v ↦ |bitBias k D i (v-u)|

theorem translated_gap (u v : Piv) (w : Batch k) :
    Leakage.gap k Q (fun X ↦ readout k (alter k (v-u) D) (X+w)) =
      test k (moved k D (w - (0,expand k u))) v := by
  rw [← add_zero v,← test_alter,test_zero]
  simp only [alter,read_moved,add_zero,map_sub]
  congr 1
  funext x
  congr 1
  ext <;> simp; abel

theorem pair_bound {ε : ℝ}
    (h : ∀ w, averageGap k (moved k D w) (duration.eval k) ≤ ε) :
    pairBias k D i ≤ ε+ε := by
  have hb (u : Piv) (b : Bool) :
      (expectation μ fun v ↦ |expectation ($ᵗ AType) fun a ↦
        test k (moved k D (delta k i b a - (0,expand k u))) v|) ≤ ε := by
    apply le_trans (Span.mono_E _ fun v ↦ abs_mean _ _)
    rw [Public.swap,← expectation_const ($ᵗ AType) ε]
    exact Span.mono_E _ fun _ ↦ h _
  unfold pairBias
  rw [← expectation_const μ (ε+ε)]
  apply Span.mono_E
  intro u
  have ht := add_le_add (hb u true) (hb u false)
  rw [← expectation_add] at ht
  apply le_trans _ ht
  apply Span.mono_E
  intro v
  rw [bitBias,calibration,divide]
  simp only [translated_gap]
  exact abs_sub _ _

include hl ho in
theorem pair_bias_secure :
    negligible (fun j ↦ ENNReal.ofReal (pairBias j (O j) (idx j))) := by
  let G := fun j (w : Batch j) ↦ averageGap j (moved j (O j) w) (duration.eval j)
  choose w _ hw using fun j ↦ Finset.exists_max_image Finset.univ (G j) Finset.univ_nonempty
  have hu : Small (fun j ↦ moved j (O j) (w j)) (queryPoly B) := by
    intro j
    rw [query_eval]
    obtain ⟨J',inst,p,f,hn,ht,hf,he⟩ := IntervalCover.Circuit.Gates.Decode.translated
      (native j) (publicSamples j) (show modulus j = 2^width j by unfold modulus; rfl)
      (ho j) (w j)
    exact ⟨J',inst,p,f,hn,ht,fun a ↦ (hf a).budget (Nat.le_succ _),he⟩
  have he := average_secure _ _ hl _ hu enough
  refine negligible_of_le ?_ (negligible_ofReal_add he he)
  intro j
  exact ENNReal.ofReal_le_ofReal (pair_bound j _ _ (fun y ↦ hw j y (Finset.mem_univ _)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
