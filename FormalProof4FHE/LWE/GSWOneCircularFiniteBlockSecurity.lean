import FormalProof4FHE.LWE.GSWOneCircularBlockLWELarger
import FormalProof4FHE.LWE.GSWOneCircularIntervalDepthSecurity

/-! # A single ordinary LWE batch for finite stored-key and IND-CPA bounds -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FiniteBlock
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open NativeBlock (pad pad_gate pad_real pad_fair Apart)
open IntervalDepth (law real_law zero_law)
open NativeInterior (outside outside_fixed)
open NativeResize (query query_gate query_fair)
open Restriction (join)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Switch.Slice.Partial.Graph.Gates.Unread (loss)
open Finset

/-! ## Ordinary binary LWE for one fixed block, with signed averaging -/

section

variable (k : ℕ)
local notation "M" => count k
local notation "S" => StoredParity.Circuit.wires k
local notation "Obs" => HelperEntropy.Observation k
local notation "Ks" => Bits (dimension k)
local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "idealView" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
variable (χ : ProbComp (ZMod (modulus k)))
local notation "trial" => Tangent.Twin.fixed χ (count k)
local notation "smallBatch" d:arg => BatchTranscript (ZMod (modulus k)) d (count k)
local notation "smallGate" d:arg => batch (modulus k) d (count k) (width k)
local notation "smallLaw" d:arg => LearningWithErrors.distr (binary d (count k) χ)
local notation "fair" d:arg => ($ᵗ (BatchTranscript (ZMod (modulus k)) d (count k)))
local notation "pureD" f:arg => fun X ↦ (pure (f X) : ProbComp Bool)

/-- One ordinary binary LWE table with the same modulus, error sampler
and number of columns as the stored experiment. The observer is given
only this table. Its gate count is explicit. -/
def Ordinary (d work : ℕ) (ε : ℝ) :=
  ∀ f : smallBatch d → Bool, Builds (smallGate d) {f} work →
    LearningWithErrors.realAdvantage (binary d M χ) (pureD f) ≤ ε

theorem randomized {d work : ℕ} {ε : ℝ} (hl : Ordinary k χ d work ε)
    {F : smallBatch d → ProbComp Bool} (hf : Mixture (smallGate d) F work) :
    |score (smallLaw d) F - score (fair d) F| ≤ ε := by
  obtain ⟨f,hs,ht⟩ := NativeHints.for_class _ hf
    (fun _ : Unit ↦ smallLaw d) (fun _ ↦ fair d) {()}
  simp only [Finset.sum_singleton] at ht
  exact ht.trans ((BlockLWE.comparison χ _).symm.le.trans (hl _ hs))

/-- Fix the exterior coordinates. The additive correction is constant
on this block, so one can average over the remaining bits before taking
the absolute value. -/
theorem cell (P : Polynomial ℕ) {d : ℕ} {ε : ℝ}
    (hl : Ordinary k χ d ((queryPoly (queryPoly P)).eval k) ε)
    (F : offer) (hf : Mixture S F (P.eval k))
    (e : Fin d ⊕ Fin (dimension k-d) ≃ Fin (dimension k))
    (b : Bits (dimension k-d)) (Z : Move) (z : Obs)
    (hz : ∀ a, Z (join e Bool (a,b)) = z) :
    |(𝔼 a, law k χ Z (join e Bool (a,b)) F) - score idealView F| ≤ ε := by
  let D := query k F z
  have hh := randomized k χ hl (pad_gate k e b D (queryPoly P) (query_gate k _ P hf z))
  rw [BlockLWE.average,← pad_fair,query_fair] at hh
  have he (a : Bits d) :
      law k χ Z (join e Bool (a,b)) F = score (trial a) (pad k e b D) := by
    rw [← pad_real]
    unfold IntervalDepth.law
    rw [hz]
    rfl
  simpa only [he] using hh

theorem translated (P : Polynomial ℕ) {d : ℕ} {ε : ℝ}
    (hl : Ordinary k χ d ((queryPoly (queryPoly P)).eval k) ε)
    (F : offer) (hf : Mixture S F (P.eval k))
    (T : Finset (Fin (dimension k))) (ht : d ≤ T.card) (Z : Move)
    (hz : ∀ s v, Apart T s v → Z v = Z s) :
    |(𝔼 s, law k χ Z s F) - score idealView F| ≤ ε := by
  rw [NativeBlock.cell_mean (fun _ ↦ T) (fun _ _ _ ↦ rfl) (fun s ↦ law k χ Z s F),
    ← expect_const (ι := Ks) univ_nonempty (score idealView F),← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun s _ ↦ ?_)
  rw [NativeBlock.average_cell ht s (fun t ↦ law k χ Z t F),
    ← expect_const (ι := Bits (dimension k - d)) univ_nonempty (score idealView F),
    ← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun b _ ↦ ?_)
  exact cell k χ P hl F hf (Interaction.layout ht) (NativeBlock.exterior ht s b) Z (Z s)
    (fun a ↦ hz _ _ (NativeBlock.cell_kept ht s a b))

end

/-! ## Finite bounds for the genuine stored key and the zero key -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "S" => StoredParity.Circuit.wires k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "view" => StoredParity.Circuit.View k
local notation "idealView" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
variable (χ : ProbComp (ZMod (modulus k)))
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) χ
local notation "zeroView" => GSWOneCircular.zero (native k) (dimension k) (publicSamples k) χ
local notation "pureD" f:arg => fun X ↦ (pure (f X) : ProbComp Bool)

noncomputable def work (b : ℕ) :=
  (queryPoly (queryPoly (Polynomial.C b))).eval k

theorem read (b : ℕ) {d : ℕ} {ε : ℝ} (hl : Ordinary k χ d (work k b) ε)
    (f : view → Bool) (hf : Builds S {f} b) (hr : NativeSize.Reads k d f) :
    |score realView (pureD f) - score idealView (pureD f)| ≤ loss k + ε := by
  obtain ⟨A,V,hd,ha,hu⟩ := hr
  have hg : Mixture S (pureD f) ((Polynomial.C b).eval k) := by
    rw [Polynomial.eval_C]
    exact SecretFilter.deterministic k _ hf
  let T : Ks → Finset (Fin N) := fun _ ↦ A
  have ht := translated k χ (Polynomial.C b) hl _ hg A hd (outside k T)
    (outside_fixed k T (fun _ _ _ ↦ rfl))
  rw [real_law]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ ht)
  rw [← expect_sub_distrib]
  exact (abs_expect_le _ _).trans (IntervalDepth.reading_bound k χ T V (fun _ ↦ ha) f hu)

theorem genuine {b d : ℕ} {ε : ℝ} (hl : Ordinary k χ d (work k b) ε)
    (h : NativeSize.Limit k d b) (F : offer) (hf : Mixture S F b) :
    |score realView F - score idealView F| ≤ loss k + ε := by
  let _ : Fintype (view) := Fintype.ofEquiv _ (encoding g N pub).symm
  obtain ⟨f,hb,ht⟩ := Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.fix _
    hf realView idealView
  exact ht.trans (read k χ b hl f hb (NativeSize.read_of_limit k hb h))

theorem blank {b d : ℕ} {ε : ℝ} (hl : Ordinary k χ d (work k b) ε)
    (hd : d ≤ dimension k) (F : offer) (hf : Mixture S F b) :
    |score zeroView F - score idealView F| ≤ ε := by
  rw [zero_law]
  have hg : Mixture S F ((Polynomial.C b).eval k) := by rwa [Polynomial.eval_C]
  exact translated k χ (Polynomial.C b) hl F hg univ (by simpa using hd) 0 (fun _ _ _ ↦ rfl)

/-- The security loss for the full stored comparison is additive. The two
applications of binary LWE use the same ordinary single-table hypothesis. -/
theorem stored {b d : ℕ} {ε : ℝ} (hl : Ordinary k χ d (work k b) ε)
    (hd : 0 < d) (hu : d ≤ (k+1)^5) (hb : b * (2*d) < (k+1)^15)
    (F : offer) (hf : Mixture S F b) :
    advantage g N pub χ F ≤ loss k + ε + ε := by
  have hn : d ≤ N := by
    rw [Correction.Worst.Padding.dim_formula]
    omega
  change |score realView F - score zeroView F| ≤ _
  have hz := blank k χ hl hn F hf
  rw [abs_sub_comm] at hz
  exact (abs_sub_le _ _ _).trans
    (add_le_add (genuine k χ hl (IntervalDepth.enough k hd hu hb) F hf) hz)

end

/-! ## A direct bound for the operational chosen-plaintext experiment -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "W" => width k
local notation "q" => modulus k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "S" => StoredParity.Circuit.wires k
local notation "idealView" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
variable (χ : ProbComp (ZMod (modulus k)))
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) χ
local notation "Attack" => GSWQuadraticPreimageGSW.StoredAdversary (native k)
  (dimension k) (publicSamples k)

noncomputable def masking :=
  ((N:ℝ) + 1) * (native k).levels * (Real.sqrt ((q:ℝ) ^ (N+1) / 2 ^ pub) / 2)

noncomputable def bias (A : Attack) :=
  |(Pr[= true | GSWMasking.operationalGame g χ A]).toReal - 1 / 2|

theorem to_ideal (A : Attack) {ε : ℝ} (h :
    |score realView (challenge g N pub A) - score idealView (challenge g N pub A)| ≤ ε) :
    bias k χ A ≤ ε + masking k := by
  rw [bias,probOutput_congr (rfl : true = true) (operational_eq g N pub χ A)]
  exact (abs_sub_le _ _ _).trans (add_le_add h (ideal_bound g N pub A))

/-- This first bound counts the composed observer, including the
challenger's public computation. The charged circuit sees the full key. -/
theorem indCPA {b d : ℕ} {ε : ℝ} (hl : Ordinary k χ d (work k b) ε)
    (hd : 0 < d) (hu : d ≤ (k+1)^5) (hb : b * (2*d) < (k+1)^15)
    (A : Attack) (hf : Mixture S (challenge g N pub A) b) :
    bias k χ A ≤ loss k + ε + masking k :=
  to_ideal k χ A (genuine k χ hl (IntervalDepth.enough k hd hu hb) _ hf)

theorem work_eq (b : ℕ) :
    work k b = b + 2 * ((N+1) * M * W * adder W + 1) := by
  simp only [work,IntervalCover.Circuit.Gates.Decode.query_eval,Polynomial.eval_C,
    IntervalCover.Circuit.Gates.Decode.queryCost]
  ring

end

end FormalProof4FHE.LWE.GSWOneCircular.FiniteBlock
