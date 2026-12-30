import FormalProof4FHE.LWE.GSWOneCircularPlaneThresholdSecurity
import FormalProof4FHE.LWE.GSWOneCircularWindowBlockSecurity

/-! # Combining sampled comparisons and binary polynomial tests in one block -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PlanePatch
open Matrix Filter Finset
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open NativeParity (offset)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalDepth (law)
open BitPlane (charge)
open IntervalCover (radiusAt)
open NativeInterior (outside)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open GSWQuadraticPreimageGSW
open PlaneSample (Supported At)
open WindowGap (digits price Within)
open WindowStored (Restricted)
open IntervalBits (high low Live)

/-! ## Different comparisons for different high product columns -/

section
variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k
local notation "mark" => stamp (native k) (publicSamples k)
local notation "offer" => ViewObserver k
local notation "Obs" => HelperEntropy.Observation k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Choice" => Bits (dimension k) → Finset (Fin (dimension k))
local notation "Mid" => IntervalCover.noise k
local notation "σ" => IntervalBits.band k
local notation "Positions" => Set (Fin (count k))
local notation "Start" => WindowGap.first k
local notation "t₀" d:arg => WindowGap.blocks k d

def Accepts (h d : ℕ) (D : offer) (s : Ks) (T : Rows) :=
  ∃ J : Positions, Restricted k s J Start d D ∧
    ∀ c ∉ J, Supported k h D c (high k T σ s c)

noncomputable def shift (T : Choice) (J : Ks → Positions) (s : Ks) : Y :=
  fun c ↦ if c ∈ J s then 0 else high k (T s) σ s c

noncomputable def between (T : Choice) (J : Ks → Positions) : Move :=
  fun s ↦ mark s - (0,shift k T J s)

theorem sub (s : Ks) (X Z : Obs) : offset s (X-Z) = offset s X - offset s Z := by
  rw [eq_sub_iff_add_eq,← NativeMeasure.offset_add,sub_add_cancel]

theorem changed (T : Choice) (J : Ks → Positions) (s : Ks) :
    offset s (mark s) - offset s (between k T J s) = shift k T J s := by
  rw [between,sub,sub_sub_cancel]
  simp [NativeParity.offset]

theorem remaining (T : Choice) (J : Ks → Positions) (s : Ks) :
    WindowBatch.Near (J s) Start (offset s (between k T J s - outside k T s)) := by
  have he : offset s (mark s) = offset s (outside k T s) + high k (T s) σ s + low k (T s) σ s :=
    IntervalBits.phases k (T s) σ s
  have hm := sub_eq_iff_eq_add.mp (changed k T J s)
  have hx : offset s (between k T J s - outside k T s) =
      high k (T s) σ s - shift k T J s + low k (T s) σ s := by
    rw [sub]
    rw [← sub_eq_iff_eq_add'.mpr hm,he]
    abel
  intro c hc
  rw [hx,Pi.add_apply,Pi.sub_apply,shift,ite_eq_right hc,sub_self,zero_add]
  exact IntervalBits.low_bound _ _ _ _ _

theorem selected {h d : ℕ} (hk : 1 ≤ k) (hl : digits k ≤ Start) (hd : Within k d)
    (D : offer) (T : Choice) (hh : ∀ s, Accepts k h d D s (T s)) :
    (𝔼 s, |law k Mid mark s D - law k Mid (outside k T) s D|) ≤
      charge k h + price k Start (t₀ d) (radiusAt k) := by
  choose J hj hu using hh
  have hc : ∀ s c, Supported k h D c ((offset s (mark s) - offset s (between k T J s)) c) := by
    intro s c
    rw [changed,shift]
    split
    · exact PlaneSample.zero_supported k _ _ _
    · exact hu s c (by assumption)
  refine le_trans ?_ (add_le_add (PlaneSample.selected k Mid _ _ D h hc)
    (WindowStored.selected k (radiusAt k) hk hl (Nat.sub_le _ _) hd J
      (between k T J) (outside k T) (fun _ ↦ D) hj (remaining k T J)))
  rw [← expect_add_distrib]
  exact expect_le_expect fun _ _ ↦ abs_sub_le _ _ _

end

/-! ## The mask condition at just the active high positions -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Level" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "σ" => IntervalBits.band k
local notation "Start" => WindowGap.first k

theorem empty {D : ViewObserver k} {m : ℕ} (hd : Mixture wire D m) (s : Ks) (d : ℕ) :
    Restricted k s ∅ Start d D := by
  obtain ⟨I,_,p,f,hp,hs,_,he⟩ := hd
  exact ⟨I,inferInstance,p,f,hp,hs,fun _ _ _ hj ↦ (Set.notMem_empty _ hj).elim,he⟩

theorem by_degree {D : ViewObserver k} {s : Bits (dimension k)} {T : Finset (Fin (dimension k))}
    {d : ℕ} (hd : Restricted k s (WindowBlock.targets k T s) Start d D) (h : ℕ) :
    Accepts k h d D s T := by
  refine ⟨_,hd,?_⟩
  intro c hc
  have hz : high k T σ s c = 0 := not_not.mp hc
  rw [hz]
  exact PlaneSample.zero_supported k _ _ _

def Tests (h : ℕ) (D : offer) (s : Ks) (T : Rows) :=
  ∀ (i j : Fin N), Live k T s i j → ∀ (r : Level), Start ≤ r.val →
    ∀ l ∈ Ico r.val W, At k h D (levelRow k (i,j.succ) r) l

theorem by_tests {D : ViewObserver k} {m h : ℕ} (hd : Mixture wire D m) (s : Ks) (T : Rows)
    (ht : Tests k h D s T) (d : ℕ) : Accepts k h d D s T := by
  refine ⟨∅,empty k hd s d,?_⟩
  intro c _
  by_cases hx : high k T σ s c = 0
  · rw [hx]
    exact PlaneSample.zero_supported k _ _ _
  refine NativePad.columns k (P := fun a ↦ high k T σ s a ≠ 0 →
    Supported k h D a (high k T σ s a)) ?_ ?_ c hx
  · intro i hi
    exact (WindowBlock.public_free k T s i hi).elim
  intro i j r hi
  cases j using Fin.cases with
  | zero => exact (WindowBlock.body_free k T s i r hi).elim
  | succ j =>
    obtain ⟨hl,hr⟩ := WindowBlock.internal k T s i j r hi
    refine ⟨r.val,-1,r.isLt.le,?_,ht i j hl r hr⟩
    erw [IntervalBits.high,NativeHints.address_pair]
    change W - σ ≤ r.val at hr
    simp only [ite_eq_left (And.intro hl hr),mul_neg_one]

theorem empty_block {D : ViewObserver k} {m : ℕ} (hd : Mixture wire D m) (h d : ℕ) (s : Ks) :
    Accepts k h d D s ∅ := by
  exact by_tests k hd s ∅ (h := h) (fun _ _ hi ↦ (Finset.notMem_empty _ hi.1).elim) d

end

end FormalProof4FHE.LWE.GSWOneCircular.PlanePatch
