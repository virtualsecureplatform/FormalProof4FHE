import FormalProof4FHE.LWE.GSWOneCircularPackedRangeSecurity

/-! # Interpolation witnesses for individual stored transcripts -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PackedWitness
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open CliquePacking (blockSize delta scoreGap pack)
open Interaction (Groups)
open PackingDegree (profile)

open Switch.Slice.Partial.Graph.Owners.Combined.Active renaming size_eq → dimension_eq

open ShiftReports (vote mean_vote)
open NativeShift (shifted)
open PackedBlend (Reproduced)

section
variable {α : Type} [Fintype α] {t u : ℕ}

theorem collect (R : ProbComp α) (g : α → Groups u → ℝ)
    (hg : ∀ x, Reproduced t (g x)) :
    Reproduced t (fun S ↦ expectation R fun x ↦ g x S) := by
  unfold expectation
  exact PackedBlend.linear _ _ g (fun x _ ↦ hg x)

theorem absolute (R : ProbComp α) (f g : α → ℝ) (D : α → ProbComp Bool)
    (h : ∀ x, |f x - g x| ≤ vote D x) :
    |expectation R f - expectation R g| ≤ score R D := by
  rw [← mean_vote R D,← SquaredBias.expectation_sub]
  unfold expectation
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  rw [abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (h _) ENNReal.toReal_nonneg

end

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "modes" u:arg => Fin u → Finset (Fin (dimension k)) → Bits (dimension k)
local notation "Packs" u:arg => pack (dimension k) (blockSize k) (Fin u)
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)
local notation "O" => StoredView (native k) (dimension k) (publicSamples k)
local notation "Hs" u:arg => Fin u → Finset (Fin (dimension k))

variable {u t : ℕ}

noncomputable def grid (a : modes u) (H : Hs u) (D : offer) (X : O) (S : Groups u) :=
  vote (shifted k D (0,delta k a H S)) X - score fair D

def Covers (t : ℕ) (a : modes u) (H : Hs u) (D E : offer) :=
  ∀ X : O, ∃ g : Groups u → ℝ, Reproduced t g ∧ ∀ S, |grid k a H D X S - g S| ≤ vote E X

theorem single (a : modes u) (H : Hs u) (D E : offer) (h : Covers k t a H D E) :
    ∃ g : Groups u → ℝ, Reproduced t g ∧ ∀ S,
      |scoreGap k D (delta k a H S) - g S| ≤ score realView E := by
  let _ : Fintype O := Fintype.ofEquiv _ (encoding (native k) N (publicSamples k)).symm
  choose g hg he using h
  refine ⟨_,collect realView g hg,fun S ↦ ?_⟩
  have hp := absolute realView (fun X ↦ grid k a H D X S)
    (fun X ↦ g X S) E (fun X ↦ he X S)
  simp only [grid,SquaredBias.expectation_sub,expectation_const,mean_vote] at hp
  exact hp

theorem together (a : modes u) (D : offer) (E : (Hs u) → offer)
    (h : ∀ H ∈ Packs u, Covers k t a H D (E H)) :
    ∃ g : Groups u → ℝ, Reproduced t g ∧ ∀ S,
      |profile k a (scoreGap k D) 0 S - g S| ≤ 𝔼 H ∈ Packs u, score realView (E H) := by
  choose g hg he using fun H : ↥(Packs u) ↦ single k a H.val D _ (h H.val H.property)
  refine ⟨_,PackedBlend.average Finset.univ g (fun H _ ↦ hg H),fun S ↦ ?_⟩
  rw [profile,ActiveSet.subtype_mean,ActiveSet.subtype_mean (Packs u),
    ← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun H _ ↦ by
    simpa only [add_zero] using he H S)

end

end FormalProof4FHE.LWE.GSWOneCircular.PackedWitness
