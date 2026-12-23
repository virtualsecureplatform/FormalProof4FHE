import FormalProof4FHE.LWE.GSWOneCircularStoredParityBinaryControls
import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftLeakage

/-! # Retaining every product incident to a revealed coordinate -/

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

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Hard Builds)
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

open Digits.BinaryControls (omitBits visible hidden patch difference)
local notation "R" => ZMod (modulus k)
variable (T : Finset (Fin (dimension k)))

def maskOf : Secret k := fun i ↦ decide (i ∈ T)

def removed (s : Secret k) := cross k (omitBits k T s)

def redact (x : Sample k) : Batch k := x.2 + actual k x - ((0,removed k T x.1) : Batch k)

theorem preserved (x : Sample k) (j : Fin M) (hj : visible k T j) :
    (redact k T x).2 j = (x.2 + actual k x).2 j := by
  simp only [redact,Prod.snd_sub,Pi.sub_apply,removed,hidden k T _ _ hj,sub_zero]

theorem pivots (s : Secret k) :
    removed k T s = Orbit.spread (allBits k) (native k) (publicSamples k)
      (Triangle.signal 0 (omitBits k T s)) := cross_eq k _

def template (t : Secret k) : Batch k :=
  genuine k + patch k (keep k (maskOf k T) t)

theorem on_match (x : Sample k) (t : Secret k)
    (h : keep k (maskOf k T) x.1 = keep k (maskOf k T) t) :
    redact k T x = x.2 + applyShift k (template k T t) x.1 := by
  have he : (binaryEmbed (omitBits k T x.1) : Fin N → R) =
      binaryEmbed x.1 - binaryEmbed (keep k (maskOf k T) t) := by
    rw [← h]
    funext i
    by_cases hi : i ∈ T <;> simp [binaryEmbed,omitBits,keep,maskOf,hi]
  have hu := difference k x.1 (keep k (maskOf k T) t)
  rw [← he] at hu
  have ha : applyShift k (template k T t) x.1 = applyShift k (genuine k) x.1 +
      (0,(applyShift k (patch k (keep k (maskOf k T) t)) x.1).2) := by
    simp [template,applyShift,genuine,vecMul_add,add_assoc]
  rw [redact,split_signal,ha,← hu]
  rw [show ∀ a b : Body k, ((0,a + b) : Batch k) = (0,a) + (0,b) by
    intro a b; simp]
  unfold removed cross
  abel

theorem mean_add (D : Batch k → ℝ) (z : Batch k) :
    mean k (fun X ↦ D (X + z)) = mean k D := by
  unfold mean
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
  exact congrArg (fun x : ℝ ↦ x / _) (Fintype.sum_equiv (Equiv.addRight z) _ _ fun _ ↦ rfl)

theorem affine_bound (D : Batch k → ℝ) (I t : Secret k) (z : Batch k)
    {ε : ℝ} (h : ∀ y, |advantageAt k D y| ≤ ε) :
    |expectation (source k) (fun x ↦ if keep k I x.1 = keep k I t then
      D (x.2 + applyShift k z x.1) - mean k D else 0)| ≤ ε := by
  let w : Batch k := (-z.1,z.2)
  let F := fun X : Batch k ↦ D (X + w)
  have hm : mean k F = mean k D := mean_add k D w
  have hb (y) : |advantageAt k F y| ≤ ε := by
    rw [advantageAt,hm]
    simp only [F,add_assoc]
    exact h (y+w)
  refine le_trans (le_of_eq ?_) (restrict_bound k F I t hb)
  apply congrArg abs
  rw [bias,hm]
  simp only [source,Pair.instanceDraw,Span.bind_E,expectation_pure]
  apply congrArg (expectation _)
  funext s
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
  refine congrArg (fun t : ℝ ↦ t / _) ?_
  refine Fintype.sum_equiv (Equiv.addRight z.1) _ _ fun A ↦ ?_
  simp only [applyShift,F,w,Prod.mk_add_mk,Equiv.coe_addRight,add_zero,
    add_neg_cancel,vecMul_add,add_assoc,add_left_comm]

def onPath (s t : Secret k) := keep k (maskOf k T) s = keep k (maskOf k T) t

noncomputable def branch (t : Secret k) (D : View k → Bool) (w : Batch k) :=
  expectation (source k) fun x ↦ if onPath k T x.1 t then
    bit k D (redact k T x + w) - mean k (bit k D) else 0

theorem branch_bound (t : Secret k) (D : View k → Bool) (w : Batch k) {ε : ℝ}
    (hu : ∀ y, |advantageAt k (bit k D) y| ≤ ε) :
    |branch k T t D w| ≤ ε := by
  let F := fun X ↦ bit k D (X + w)
  have hm : mean k F = mean k (bit k D) := mean_add k _ w
  have hb (y) : |advantageAt k F y| ≤ ε := by
    rw [advantageAt,hm]
    simp only [F,add_assoc]
    exact hu (y+w)
  refine le_trans (le_of_eq ?_) (affine_bound k F (maskOf k T) t (template k T t) hb)
  rw [hm]
  apply congrArg abs
  apply congrArg (expectation _)
  funext x
  unfold onPath
  split
  next h => rw [on_match k T x t h]
  rfl

theorem uniform_branch (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun j ↦ ENNReal.ofReal (ε j)) ∧
      ∀ j T t (D : View j → Bool), Builds (wires j) {D} (P.eval j) →
        ∀ w, |branch j T t D w| ≤ ε j := by
  obtain ⟨ε,he,hu⟩ := uniform hl P
  exact ⟨ε,he,fun j T t D hd w ↦ branch_bound j T t D w (hu j D hd)⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage
