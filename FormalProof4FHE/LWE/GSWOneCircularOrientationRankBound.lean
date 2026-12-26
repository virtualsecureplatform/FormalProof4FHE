import FormalProof4FHE.LWE.GSWOneCircularAdviceRankStored
import FormalProof4FHE.LWE.GSWOneCircularNativeDisclosureBlock

/-! # Rank across all orientations of a normalized batch -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.OrientationRank

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView GSWMixedStoredView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Small Hard Mixture)
open StoredParity.Circuit
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (blank observe_blank)
open IntervalCover.Circuit.Gates.Decode (unpack)
open NativeDisclosure (post force Paid Families Bounded Safe safe_of_paid restored)
open NativeOrientation (unpacked normal)
open Parity (combine)
open BoundedMoment

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "K" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "S" => StoredParity.Circuit.wires k
local notation "quota" => NativeHints.budget k

/-- The columns choose the orientation. Rows range over all valid
normalized batches, with repetitions. -/
noncomputable def table (d : Family) : Matrix Obs K ℝ :=
  Matrix.of fun X a ↦ Pr[= true | d a (save (normal k X))].toReal

def tests (d : Family) (u : K → K) (b : K) : Family :=
  fun s ↦ post k b (d (combine (u s) b))

theorem rank_le (d : Family) (u : K → K) (b : K) :
    (AdviceRank.table k (tests k d u b)).rank ≤ (table k d).rank := by
  let g := fun X : Obs ↦ NativePivot.place k Finset.univ b X
  let w := fun s ↦ combine (u s) b
  have he : AdviceRank.table k (tests k d u b) = (table k d).submatrix g w := by
    ext X s
    simp only [AdviceRank.table,table,tests,post,unpacked,force,unpack,readView_storeTranscript,
      Matrix.submatrix_apply,of_apply,g,w]
  rw [he]
  exact Matrix.rank_submatrix_le _ g w

theorem paid {r : ℕ} {ε : ℝ}
    (h : AdviceRank.Bound k (NativeOrientation.charge.eval k + r) ε)
    (d : Family) (hd : ∀ a, Mixture S (d a) r) (hr : (table k d).rank ≤ quota)
    (u : K → K) : Paid k u d ε := by
  intro b
  have hx := h (tests k d u b) (fun _ ↦ NativeDisclosure.post_size k _ _ (hd _))
    ((rank_le k d u b).trans hr)
  simpa only [AdviceRank.gap,observe_blank,NativeDisclosure.deviation,NativeHints.translated,
    Extrapolate.score,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,add_zero,
    tests,LawfulMonad.pure_bind,liftObserver] using! hx

theorem security (hl : Hard dimension) (P : Polynomial ℕ)
    (d : Families) (hd : Bounded P d)
    (h : ∀ᶠ i in atTop, (table i (d i)).rank ≤ NativeHints.budget i) : Safe d := by
  obtain ⟨ε,he,hx⟩ := AdviceRank.security hl (NativeOrientation.charge + P)
  refine safe_of_paid _ he ?_
  filter_upwards [hx,h] with i hi hi'
  rw [Polynomial.eval_add] at hi
  exact ⟨paid i hi.2 (d i) (hd i) hi' id,paid i hi.2 (d i) (hd i) hi' _⟩

/-- A criterion on the original observer, after fixing the normalized
batch and repacking it in all orientations. -/
theorem original (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (h : ∀ᶠ i in atTop, (table i (restored i (d i))).rank ≤ NativeHints.budget i) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i))) := by
  have he := security hl (NativeFlip.cost P) (fun i ↦ restored i (d i))
    (fun i ↦ NativeDisclosure.restored_size i P (d i) (hd i)) h
  simpa only [NativeDisclosure.Safe,NativeDisclosure.restored_eq] using he

end

end FormalProof4FHE.LWE.GSWOneCircular.OrientationRank
