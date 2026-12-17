import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountTickets

/-! # Noise absorption with a different displacement on each path -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Fragile (grid prime removed pairs mass altered)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "key" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable (i : Fin (Fragile.prime k ^ 2)) (s : Secret k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
variable {L : Type} [Fintype L] (path : Batch k → L)


local notation "rad" => wideRadius k
local notation "ideal" r => fixedRealView (p := publicSamples k) (native k)
  (UniformInterval.draw (modulus k) r) s
local notation "cap" => (narrowPrecision k + GSWOneCircular.weight k)
local notation "α" => share (count k) (wideRadius k) ((narrowPrecision k + GSWOneCircular.weight k))

def tiny (d : Body k) : Prop :=
  ∀ j, (LatticeCrypto.centeredRepr (d j)).natAbs ≤ (narrowPrecision k + GSWOneCircular.weight k)

theorem scaled_move (Z : Table k) (b d : Body k) (hd : tiny k d)
    (D : Batch k → ℝ) (hn : ∀ X, 0 ≤ D X) :
    α * (expectation (ideal rad) fun X ↦ D (phaseMove k s Z (b-d) X)) ≤
    expectation (ideal (rad+cap)) (fun X ↦ D (X + (0,b))) := by
  simp only [fixedRealView,GSWBinaryRandomization.realView,Span.bind_E,expectation_pure]
  let w := GSWBinaryRandomization.signal (shape (native k) N (publicSamples k))
    (GSWMixedStoredView.weight (native k) N (publicSamples k)) (binaryEmbed s)
  let F := fun (A : Table k) (e : Body k) ↦ D ((A,binaryEmbed s ᵥ* A + w + e) + (0,b))
  let G := fun A ↦ expectation (ProbComp.sampleIID M
    (UniformInterval.draw (modulus k) (rad+cap))) (F A)
  refine le_trans (b := expectation ($ᵗ Table k) fun A ↦ G (A + Z)) ?_ ?_
  · rw [← expectation_const_mul]
    apply Span.mono_E
    intro A
    let J := fun e ↦ D (phaseMove k s Z (b-d) (A,binaryEmbed s ᵥ* A + w + e))
    refine (ticket_embed rad cap d hd J (fun _ ↦ hn _)).trans ?_
    apply Span.mono_E
    intro e
    unfold J F
    apply le_of_eq
    apply congrArg D
    refine Prod.ext (by simp [phaseMove]) ?_
    simp only [phaseMove,vecMul_add,Prod.snd_add]
    abel
  change _ ≤ expectation ($ᵗ Table k) G
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
  exact le_of_eq (congrArg (fun x : ℝ ↦ x / _) (Fintype.sum_equiv (Equiv.addRight Z) _ _
    (fun _ ↦ rfl)))

theorem sample_event (P : Batch k → Prop) :
    |(expectation (key s) fun X ↦ if P X then (1:ℝ) else 0) -
     (expectation (ideal rad) fun X ↦ if P X then (1:ℝ) else 0)| ≤ (M:ℝ) * (1/2:ℝ)^retries k := by
  have h := (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    ((tvDist_map_le (fun X ↦ decide (P X)) _ _).trans
      (WeakCompiler.ticket (native k) (n := N) (publicSamples k) rad (retries k) s))
  simpa only [← RandomCheck.indicator,expectation_map,decide_eq_true_eq] using! h


theorem event_one (P : Batch k → Prop) (μ : ProbComp (Batch k)) :
    (expectation μ fun X ↦ if P X then (1:ℝ) else 0) +
    (expectation μ fun X ↦ if ¬P X then (1:ℝ) else 0) = 1 := by
  rw [← expectation_add]
  conv_rhs => rw [← expectation_const μ 1]
  apply congrArg (expectation _)
  funext X
  by_cases h : P X <;> simp [h]

private theorem accounting_noise (x y a n b t : ℝ) (h : x-y ≤ n*t)
    (hn : 0 ≤ y) (hy : y ≤ 1) (hu : 1-a ≤ 2*n*b) (h1 : 0 ≤ n) (h2 : 0 ≤ b) (h3 : 0 ≤ t) :
    x ≤ a*y + 2 * (n * (b + 2*t)) := by
  linarith only [h,mul_nonneg h1 h3,(mul_le_mul_of_nonneg_right hu hn).trans
    (mul_le_of_le_one_right (by positivity) hy)]

theorem remove_share (P : Batch k → Prop) :
    (expectation (key s) fun X ↦ if P X then (1:ℝ) else 0) ≤
    α * (expectation (ideal rad) fun X ↦ if P X then (1:ℝ) else 0) +
    2 * GSWOneCircular.overhead (count k) k := by
  have hl := (abs_le.mp (sample_event k s P)).2
  have hn : (expectation (ideal rad) fun X ↦ if P X then (1:ℝ) else 0) ≤ 1 := by
    conv_rhs => rw [← event_one k P (ideal rad)]
    exact le_add_of_nonneg_right (nonneg_mean _ fun _ ↦ by split <;> norm_num)
  have hm : 0 ≤ (expectation (ideal rad) fun X ↦ if P X then (1:ℝ) else 0) :=
    nonneg_mean _ fun _ ↦ by split <;> norm_num
  exact accounting_noise _ _ _ _ _ _ hl hm hn (share_lower M rad ((narrowPrecision k + GSWOneCircular.weight k)))
    (by positivity) (by positivity) (by positivity)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
