import FormalProof4FHE.LWE.GSWOneCircularMaskComparisonSpectrum

/-! # Long mask labels and response-dependent lists -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskComparison
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open PairPacking (Meets)

open NativeHints (response body upperPart record observeBody)
open NativeFixedBody (uniform)
open NativeSketch (centered total deviation)
open NativeTag (OnMasks Local)
open NativeBlock (Price)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (gadgetBlock levelRow)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open LabelledBlock (gap)
open PairCertificates (Fractional tail)
open LocalChanges (Bound)
open PairMass (rounds)
open IntervalBits (band)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshCertificates (same detail)
open RareShift (diff)

open NativeHints (address internal)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (signal_product at_level product)
open NativeSketch (charge residual)
open LabelledBlock (phase translate)


open NativeHints (expose)
open CommonPhase (Signed Term)


open MaskResponse (Factors expanded Factored)

/-! ## Response-dependent functions of long labels -/

section

variable {X : Type} {n r : ℕ} {S : Signals X}
local notation "wSign" a:arg b:arg => (Parity.walsh a b : ℝ)

noncomputable def coeff (g : Bits n → ℝ) (a : Bits n) :=
  ∑ u, g u * (wSign a u / Fintype.card (Bits n))

theorem inversion (g : Bits n → ℝ) (v : Bits n) :
    g v = ∑ a, coeff g a * wSign a v := by
  simp only [coeff,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,← indicator]
  simp

theorem bound (g : Bits n → ℝ) (a : Bits n) :
    |coeff g a| ≤ (∑ u, |g u|) / Fintype.card (Bits n) := by
  unfold coeff
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  have h : |wSign a u| = 1 := by
    rcases Parity.unit a u with he|he <;> simp [he]
  rw [abs_mul,abs_div,h,Nat.abs_cast,mul_one_div]

end

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Y" => Correction.Affine.Body k
local notation "wire" => StoredParity.Circuit.wires k
local notation "SetK" => Finset (Fin (dimension k))
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

local notation "ViewK" => StoredParity.Circuit.View k

variable (D : ViewObserver k)

variable {n : ℕ}
variable {I : Type} [Fintype I]
local notation "fv" => I → Y → ViewK → Bits n
local notation "wt" => I → Y → Bits n → ℝ
local notation "seen" H:arg i:arg y:arg => expose k (H i) y
local notation "readMask" v:arg H:arg i:arg y:arg A:arg =>
  v i (expose k (H i) y) (save (A,0))

theorem kernels {d r p : ℕ} {B : ℝ} (H : I → SetK) (v : fv) (a : I → Y → ℝ) (g : wt)
    (hd : ∀ i, d ≤ (H i).card) (hp : n*(r+1) ≤ p)
    (hg : ∀ i b j, Builds wire {fun X ↦ v i b X j} r)
    (hw : ∀ i y, (∑ u, |g i y u|) ≤ a i (seen H i y))
    (hb : (𝔼 y, ∑ i, a i (seen H i y)) ≤ B)
    (he : ∀ y, ∃ c : ℝ, ∀ A, response k D A y = c +
      ∑ i, g i y (readMask v H i y A)) :
    Factors k D d p (2*B) := by
  let L := Fintype.card (Bits n)
  have hL : (L:ℝ) ≠ 0 := by unfold L; positivity
  refine factors k D H v (fun i b _ ↦ a i b / L) (fun i y ↦ coeff (g i y))
    hd hp hg ?_ ?_ ?_
  · exact fun i y t ↦ (bound (g i y) t).trans (div_le_div_of_nonneg_right (hw i y)
      (by positivity))
  · have hs (x : ℝ) : (∑ _ : Bits n, x / L) = x := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact mul_div_cancel₀ _ hL
    simpa only [hs] using hb
  intro y
  obtain ⟨c,hc⟩ := he y
  refine ⟨c,fun A ↦ (hc A).trans ?_⟩
  exact congrArg (c + ·) (Finset.sum_congr rfl fun i _ ↦ inversion (g i y) _)

end

/-! ## Membership and equality with the full response -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Y" => Correction.Affine.Body k
local notation "wire" => StoredParity.Circuit.wires k
local notation "SetK" => Finset (Fin (dimension k))
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

local notation "ViewK" => StoredParity.Circuit.View k

variable (D : ViewObserver k)

variable {n : ℕ}
variable {I : Type} [Fintype I]

/-- The response specifies an arbitrary list of target strings.
The test producing the mask label can also read the exposed response.
Each label bit has a circuit and the combined parity budget is p. -/
def Lists (d p m : ℕ) :=
  ∃ (T : SetK) (n r : ℕ) (U : Y → Finset (Bits n)) (v : Y → ViewK → Bits n),
    d ≤ T.card ∧ n*(r+1) ≤ p ∧ (∀ y, (U y).card ≤ m) ∧
    (∀ b j, Builds wire {fun X ↦ v b X j} r) ∧
    ∀ y A, response k D A y =
      if v (expose k T y) (save (A,0)) ∈ U y then 1 else 0

theorem lists {d p m : ℕ} (h : Lists k D d p m) :
    Factors k D d p (2*m) := by
  obtain ⟨T,n,r,U,v,hd,hp,hu,hg,he⟩ := h
  let g (_ : Unit) (y : Y) (u : Bits n) : ℝ := if u ∈ U y then 1 else 0
  refine kernels k D (fun _ : Unit ↦ T) (fun _ ↦ v) (fun _ _ ↦ m) g
    (fun _ ↦ hd) hp (fun _ ↦ hg) ?_ ?_ ?_
  · rintro ⟨⟩ y
    have hf : (Finset.univ.filter fun u ↦ u ∈ U y) = U y := by ext; simp
    have ha (u : Bits n) : |g () y u| = if u ∈ U y then 1 else 0 := by
      unfold g
      split <;> simp
    simpa only [ha,← Finset.sum_filter,hf,Finset.sum_const,nsmul_eq_mul,mul_one]
      using (Nat.cast_le (α := ℝ)).mpr (hu y)
  · simp
  exact fun y ↦ ⟨0,fun A ↦ by simpa [g] using he y A⟩

theorem equality {d p r : ℕ} (hd : d ≤ T.card) (hp : n*(r+1) ≤ p)
    (u : Y → Bits n) (v : Y → ViewK → Bits n)
    (hg : ∀ b j, Builds wire {fun X ↦ v b X j} r)
    (he : ∀ y A, response k D A y =
      if v (expose k T y) (save (A,0)) = u y then 1 else 0) :
    Lists k D d p 1 := by
  refine ⟨T,n,r,fun y ↦ {u y},v,hd,hp,by simp,hg,?_⟩
  exact fun y A ↦ by simpa only [Finset.mem_singleton] using he y A

end

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

def Compares (d : ℕ → ℕ) (D : ∀ i, ViewObserver i) :=
  ∃ P L : Polynomial ℕ, ∀ᶠ i in atTop,
    Lists i (D i) (d (atRoot i)) (P.eval i) (L.eval i)

theorem factored {d : ℕ → ℕ} {D : ∀ i, ViewObserver i} (h : Compares d D) :
    Factored d D := by
  obtain ⟨P,L,ha⟩ := h
  refine ⟨P,2*L,?_⟩
  filter_upwards [ha] with i hi
  simpa using lists i (D i) hi

theorem security (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (D : ∀ i, ViewObserver i) (hD : Compares d D) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) :=
  MaskResponse.security d hd hl D (factored hD)

theorem combined (hl : Hard twoWidths) :
    Operational.Reusable fresh ∧ Operational.Through fresh 14 ∧
      ∀ D : ∀ i, ViewObserver i, Compares twoWidths D →
        negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨hc,hg⟩ := PrecisionGates.twoWidths_family hl
  exact ⟨hc,hg,security twoWidths twoWidths_fits hl⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.MaskComparison
