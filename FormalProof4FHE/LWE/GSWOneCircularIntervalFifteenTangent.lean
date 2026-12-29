import FormalProof4FHE.LWE.GSWOneCircularProjectedBatchAverage
import FormalProof4FHE.LWE.GSWOneCircularOperationalSecurity

/-! # Restoring the GSW products after translating at an arbitrary center -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalFifteen
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (gadgetBlock signal_product at_level at_public)
open PrecisionGates (Positions heavy Avoids reads atPair)
open NativePublic (run)
open NativeParity (offset offset_run)
open OuterLWE (value Close)
open IntervalCover (noise radiusAt)
open IntervalDepth (law real_law zero_law)
open NativeInterior (tagged)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux)
open Switch.Slice (whole)

/-! ## A single affine translation chosen at the center of each set of keys -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "Y" => Affine.Body k
local notation "Obs" => HelperEntropy.Observation k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Col" => Fin (count k)
local notation "signal" => StoredParity.signal (native k) (publicSamples k)
local notation "Bl" => gadgetBlock k
local notation "B" => PrecisionBudget.limit k
local notation "VSet" => Positions (dimension k) (width k)
local notation "Label" => Switch.tag (native k) (publicSamples k) (whole (dimension k))

def center (a : Ks) : Obs := SparseClique.translate k (binaryEmbed a) 0

def remainder (s a : Ks) : Y := Bl *ᵥ SparseClique.cross k (binaryEmbed s - binaryEmbed a)

theorem offset_center (s a : Ks) :
    offset s (center k a) = signal s - remainder k s a := by
  rw [remainder,← signal_product,← mulVec_sub,SparseClique.linearize,mulVec_sub]
  simp only [center,SparseClique.translate,offset,add_zero,vecMul_neg,vecMul_transpose,mulVec_mulVec]
  abel

theorem unchanged (s a : Ks) (i : Fin pub) :
    remainder k s a (publicColumn g (n := N) (p := pub) i) = 0 := at_public k _ i

theorem unflagged (A : Rows) (T : VSet) (ha : Avoids k A T)
    (s : Ks) (c : Col) (h : remainder k s (FreeSet.move A s) c ≠ 0) :
    ∃ u z, Label c = some (u,z) ∧ u ∉ heavy T B := by
  revert h
  refine NativePad.columns k (P := fun c ↦ remainder k s (FreeSet.move A s) c ≠ 0 →
    ∃ u z, Label c = some (u,z) ∧ u ∉ heavy T B) ?_ ?_ c
  · intro i
    simp [unchanged]
  intro i r l
  cases r using Fin.cases with
  | zero => simp [remainder,at_level,SparseClique.cross]
  | succ j =>
    by_cases he : i = j
    · subst j
      simp [remainder,at_level,SparseClique.cross]
    by_cases hi : i ∈ A
    · by_cases hj : j ∈ A
      · obtain ⟨z,hz⟩ := tagged k i j he l
        exact fun _ ↦ ⟨_,z,hz,PrecisionGates.outside_heavy k A T ha i j hi hj he⟩
      simp [remainder,at_level,SparseClique.cross,binaryEmbed,FreeSet.move,FreshSphere.flip,hj]
    simp [remainder,at_level,SparseClique.cross,binaryEmbed,FreeSet.move,FreshSphere.flip,hi]

end

/-! ## Statistical restoration on the lightly read pairs -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "W" => width k
local notation "q" => modulus k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "view" => StoredParity.Circuit.View k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "Y" => Affine.Body k
local notation "Obs" => HelperEntropy.Observation k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Col" => Fin (count k)
local notation "mark" => stamp (native k) (publicSamples k)
local notation "B" => PrecisionBudget.limit k
local notation "VSet" => Positions (dimension k) (width k)
local notation "raw" F:arg => liftObserver (native k) (dimension k) (publicSamples k) F
local notation "pureD" f:arg => fun X ↦ (pure (f X) : ProbComp Bool)
local notation "µ" => noise k
local notation "R" => radiusAt k
local notation "t" => retries k
local notation "tiny" => (1/2:ℝ)^k

open PrecisionBudget (Thin)

def correction (s a : Ks) : Obs := (0,remainder k s a)

def translated (s a : Ks) (F : offer) :=
  NativePublic.shift (0,offset s (center k a)) (raw F)

theorem restore_eq (s a : Ks) (F : offer) :
    law k µ mark s F = run µ s (correction k s a) (translated k s a F) := by
  rw [law,offset_run,NativePatch.stamp_offset]
  simp only [translated,offset_center,run,NativePublic.shift,correction,
    add_assoc,Prod.mk_add_mk,zero_add,add_sub_cancel]

theorem base_eq (s a : Ks) (F : offer) :
    value k µ F s (center k a) = run µ s 0 (translated k s a F) := by
  rw [value,offset_run]
  simp only [translated,run,NativePublic.shift,add_zero]

theorem low (A : Rows) (T : VSet) (ha : Avoids k A T)
    (s : Ks) (c : Col) (h : offset s (correction k s (FreeSet.move A s)) c ≠ 0)
    (f : view → Bool) (hf : reads g pub f T) : Thin W B c (raw (pureD f)) := by
  simp only [offset,correction,vecMul_zero,sub_zero] at h
  obtain ⟨u,z,hc,hu⟩ := unflagged k A T ha s c h
  have hh : (atPair T u).card < B := by simpa [heavy] using hu
  refine ⟨atPair T u,hh,?_⟩
  intro X Y' hy hx hv
  apply congrArg (fun b ↦ (pure b : ProbComp Bool))
  exact hf c u z hc X Y' hy hx (fun l i hi ↦ hv l i (by simp [atPair,hi]))

noncomputable def restoration := NativeParity.bound R t N M W tiny + tiny

theorem restore (hk : 4 ≤ k) (A : Rows) (T : VSet) (ha : Avoids k A T)
    (f : view → Bool) (hf : reads g pub f T) :
    (𝔼 s, |law k µ mark s (pureD f) - value k µ (pureD f) s (center k (FreeSet.move A s))|) ≤
      restoration k := by
  simp_rw [fun s ↦ restore_eq k s (FreeSet.move A s),base_eq]
  refine PrecisionBudget.many R t (show q = 2^W by unfold modulus; rfl)
    (PrecisionBudget.span_lt k) (PrecisionBudget.fits k hk)
    (fun s ↦ correction k s (FreeSet.move A s))
    (fun s ↦ translated k s (FreeSet.move A s) (pureD f)) ?_
  exact fun s _ c hc ↦ (low k A T ha s c hc f hf).shift _

end

end FormalProof4FHE.LWE.GSWOneCircular.IntervalFifteen
