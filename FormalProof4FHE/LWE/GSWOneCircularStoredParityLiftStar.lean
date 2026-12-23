import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftBit

/-! # Predicting one bit with all products touching it retained -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage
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
variable (i : Fin (dimension k)) (b : Bool)

theorem weighted {X J : Type} [Fintype X] [Fintype J] (p : ProbComp X)
    (w : J → ℝ) (F : J → X → ℝ) :
    expectation p (fun x ↦ ∑ j, w j * F j x) = ∑ j, w j * expectation p (F j) := by
  simp only [expectation,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem mixed {n : ℕ} {ε : ℝ}
    (hu : ∀ (D : View k → Bool), Builds (wires k) {D} n →
      ∀ y, |advantageAt k (bit k D) y| ≤ ε)
    (D : ViewObserver k) (hd : Mixture (wires k) D n) (y : Batch k) :
    |advantageAt k (readout k D) y| ≤ ε := by
  obtain ⟨J,inst,p,f,hp,ht,hf,he⟩ := hd
  have hr : readout k D = fun X ↦ ∑ j, p j * bit k (f j) X := by
    funext X
    rw [readout,he]
    simp only [bit,Sketch.accept,Correction.output]
  rw [hr,advantageAt,mean,weighted,weighted,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine le_trans (b := ∑ j, p j * ε) (Finset.sum_le_sum fun j _ ↦ ?_)
    (by rw [← Finset.sum_mul,ht,one_mul])
  rw [← mul_sub,abs_mul,abs_of_nonneg (hp j)]
  exact mul_le_mul_of_nonneg_left (hu _ (hf j) y) (hp j)

noncomputable def star (D : ViewObserver k) (w : Bool → Batch k) :=
  expectation (source k) fun x ↦
    let r := readout k D (redact k {i} x + w (x.1 i))
    if x.1 i then r else 1 - r

noncomputable def part (D : ViewObserver k) (w : Batch k) :=
  expectation (source k) fun x ↦ if x.1 i = b then
    readout k D (redact k {i} x + w) - mean k (readout k D) else 0

theorem part_bound (D : ViewObserver k) (w : Batch k) {ε : ℝ}
    (hu : ∀ y, |advantageAt k (readout k D) y| ≤ ε) :
    |part k i b D w| ≤ ε := by
  let F := fun X ↦ readout k D (X + w)
  have hm : mean k F = mean k (readout k D) := mean_add k _ w
  have hb (y) : |advantageAt k F y| ≤ ε := by
    rw [advantageAt,hm]
    simp only [F,add_assoc]
    exact hu (y+w)
  let t := fun _ : Fin N ↦ b
  refine le_trans (le_of_eq ?_) (affine_bound k F (maskOf k {i}) t (template k {i} t) hb)
  rw [hm]
  apply congrArg abs
  apply congrArg (expectation _)
  funext x
  have he : maskOf k {i} = testRow k i := by funext j; simp [maskOf,testRow]
  have hh : keep k (maskOf k {i}) x.1 = keep k (maskOf k {i}) t ↔ x.1 i = b := by
    rw [he]; exact eq_bit k i b x.1
  simp only [hh]
  split
  next h => rw [on_match k {i} x t (hh.mpr h)]
  rfl

theorem star_eq (D : ViewObserver k) (w : Bool → Batch k) :
    star k i D w - 1/2 = part k i true D (w true) - part k i false D (w false) := by
  have he : (expectation (source k) fun x ↦ if x.1 i then mean k (readout k D)
      else 1 - mean k (readout k D)) = 1/2 := by
    simp only [source,Pair.instanceDraw,Span.bind_E,expectation_pure]
    refine Eq.trans ?_ (fair k i (mean k (readout k D)))
    apply congrArg (expectation _)
    funext s
    let c := if s i then mean k (readout k D) else 1 - mean k (readout k D)
    change (expectation ($ᵗ AType) fun _ ↦ expectation noise (fun _ ↦ c)) = c
    rw [expectation_const,expectation_const]
  rw [star,← he,part,part,← SquaredBias.expectation_sub,← SquaredBias.expectation_sub]
  apply congrArg (expectation _)
  funext x
  cases h : x.1 i <;> simp

variable (idx : ∀ j, Fin (dimension j)) (hl : Hard dimension)
  (P : Polynomial ℕ) (D : ∀ j, ViewObserver j) (hd : Small D P)

include hl hd in
theorem star_secure (w : ∀ j, Bool → Batch j) :
    negligible (fun j ↦ ENNReal.ofReal |star j (idx j) (D j) (w j) - 1/2|) := by
  obtain ⟨ε,he,hu⟩ := uniform hl P
  refine negligible_of_le ?_ (negligible_ofReal_add he he)
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [star_eq]
  have h := mixed j (hu j) (D j) (hd j)
  exact (abs_sub _ _).trans (add_le_add (part_bound j _ _ _ _ h) (part_bound j _ _ _ _ h))

def Stable : Prop :=
  ∀ (B : Polynomial ℕ) (O : ∀ j, ViewObserver j), Small O B →
    negligible (fun j ↦ ENNReal.ofReal
      |forecast j (idx j) (O j) - star j (idx j) (O j) 0|)

include hl in
theorem circular_iff_star : Circular ↔ Stable idx := by
  rw [circular_iff idx hl]
  constructor
  · intro h B O ho
    refine negligible_of_le ?_ (negligible_ofReal_add (h B O ho) (star_secure idx hl B O ho 0))
    intro j
    apply ENNReal.ofReal_le_ofReal
    simp only [Pi.zero_apply]
    rw [abs_sub_comm (star j (idx j) (O j) 0) (1/2)]
    exact abs_sub_le _ _ _
  intro h B O ho
  refine negligible_of_le ?_ (negligible_ofReal_add (h B O ho) (star_secure idx hl B O ho 0))
  intro j
  exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage
