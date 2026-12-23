import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleProbeEscape

/-! # Simultaneous exclusion over polynomially many orientation plans -/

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

variable (m : ℕ)
local notation "Arr" => Fin m → Edges k
local notation "ν" => ProbComp.sampleIID m μ

variable (r : ℕ)
local notation "X" => Sample k
local notation "Y" => Edges k
local notation "𝒯" => target k
local notation "LeftFn" => Sample k → Edges k → Fin r → ℝ
local notation "RightFn" => Edges k → Fin r → ℝ

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (f : Guess k) (S : Finset (Fin (dimension k)))


open Affine.Digits
local notation "src" => Correction.source k
local notation "blind" => ($ᵗ Secret k)
variable (plan : Feedback.Plan k)

variable (t b : ℕ) (choices : Finset (Feedback.Plan k))

def AllEscape (x : X) := ∀ p ∈ choices, Escapes k f p t b x

theorem list_cost :
    ∃ p, portion k (fun x ↦ ¬ AllEscape k f t b choices x) ≤
      (choices.card:ℝ) * portion k (fun x ↦ ¬ Escapes k f p t b x) := by
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image Finset.univ
    (fun q ↦ portion k (fun x ↦ ¬ Escapes k f q t b x)) Finset.univ_nonempty
  refine ⟨p,le_trans (b := ∑ q ∈ choices, portion k (fun x ↦ ¬ Escapes k f q t b x)) ?_ ?_⟩
  · unfold portion
    rw [← Finset.sum_attach,show choices.attach = Finset.univ from rfl,← sum_expect]
    apply Span.mono_E
    intro x
    have hn (q : Feedback.Plan k) : 0 ≤ @ite ℝ (¬ Escapes k f q t b x) (Classical.propDecidable _) 1 0 := by
      split <;> norm_num
    split
    next h =>
      unfold AllEscape at h
      push Not at h
      obtain ⟨q,hq,he⟩ := h
      refine le_trans ?_ (Finset.single_le_sum (fun q _ ↦ hn q.val) (Finset.mem_univ (⟨q,hq⟩ : ↥choices)))
      simp [he]
    exact Finset.sum_nonneg fun q _ ↦ hn q.val
  simpa only [Finset.sum_const,nsmul_eq_mul] using
    Finset.sum_le_sum (s := choices) fun q _ ↦ hp q (Finset.mem_univ _)

variable (F : ∀ j, Guess j) (hf : ∀ j i, Builds (wires j) {fun v ↦ F j v i} (B.eval j))
    (P L : Polynomial ℕ) (lists : ∀ j, Finset (Feedback.Plan j))

def FewPlans := ∃ p : Polynomial ℕ, ∀ j, (lists j).card ≤ p.eval j

include hl hf in
theorem lists_secure (h : FewPlans lists) :
    negligible (fun j ↦ ENNReal.ofReal (portion j
      (fun x ↦ ¬ AllEscape j (F j) (P.eval j) (L.eval j) (lists j) x))) := by
  obtain ⟨p,hp⟩ := h
  choose q hq using fun j ↦ list_cost j (F j) (P.eval j) (L.eval j) (lists j)
  refine negligible_of_le ?_ (scaled p (escape_secure hl B F hf q P L))
  intro j
  exact ENNReal.ofReal_le_ofReal ((hq j).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hp j)) (portion_pos j _)))

def AfterPlans (e : Sample k → Prop) (x : X) := e x ∧ AllEscape k f t b choices x

include hl hf in
theorem plans_iff (h : FewPlans lists) (events : ∀ j, Sample j → Prop) :
    negligible (fun j ↦ ENNReal.ofReal (portion j (events j))) ↔
    negligible (fun j ↦ ENNReal.ofReal (portion j
      (AfterPlans j (F j) (P.eval j) (L.eval j) (lists j) (events j)))) := by
  constructor
  · intro hu
    refine negligible_of_le ?_ hu
    intro j
    apply ENNReal.ofReal_le_ofReal
    apply Span.mono_E
    intro x
    unfold AfterPlans
    split_ifs <;> grind
  intro hu
  refine negligible_of_le ?_ (negligible_ofReal_add hu (lists_secure hl B F hf P L lists h))
  intro j
  apply ENNReal.ofReal_le_ofReal
  unfold portion
  rw [← expectation_add]
  apply Span.mono_E
  intro x
  unfold AfterPlans
  split_ifs <;> grind

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
