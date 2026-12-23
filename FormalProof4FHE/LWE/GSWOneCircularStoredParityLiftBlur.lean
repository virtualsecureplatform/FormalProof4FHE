import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftSlice

/-! # Uniform comparison for the high-digit average on every secret -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice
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

variable (D : ViewObserver k) (φ : Signal k)

theorem draw_eq (s : Secret k) :
    centered k φ (readout k D) s =
      Sketch.accept (StoredParity.draw (fresh k) s (φ s) >>=
        liftObserver (native k) N (publicSamples k) D) - mean k (readout k D) := by
  rw [centered,Sketch.accept,PartialSearch.event]
  unfold atSecret
  rw [Public.swap]
  simp only [StoredParity.draw,Span.bind_E,expectation_pure,add_comm (φ s),add_assoc]
  rfl

theorem high_eq (s : Secret k) (z : Batch k) :
    (expectation ($ᵗ Body k) fun u ↦ response k (readout k D) φ s (z + (0,W • u))) =
      Sketch.accept (StoredParity.draw (fresh k) s ((φ + phase k z) s) >>=
        StoredParity.high (cutoff k) (liftObserver (native k) N (publicSamples k) D)) -
      mean k (readout k D) := by
  simp only [response,draw_eq,SquaredBias.expectation_sub,expectation_const]
  refine congrArg₂ (· - ·) ?_ rfl
  unfold Sketch.accept StoredParity.high StoredParity.smear
  conv_rhs => rw [probOutput_congr (rfl : true = true) (evalDist_bind_bind_swap _ _ _),
    PartialSearch.event]
  apply congrArg (expectation _)
  funext u
  have hh : phase k (z + (0,W • u)) s = phase k z s + W • u := by
    rw [phase_add]
    simp [phase]
  simp only [StoredParity.draw,bind_assoc,pure_bind,Pi.add_apply,hh,add_assoc,add_comm (W • u)]

theorem blur (s : Secret k) (z : Batch k) :
    |expectation ($ᵗ Body k) (fun u ↦ response k (readout k D) φ s (z + (0,W • u)))|
      ≤ overhead M k := by
  rw [high_eq]
  have he : mean k (readout k D) =
      Sketch.accept (($ᵗ Batch k) >>= liftObserver (native k) N (publicSamples k) D) := by
    rw [mean,Sketch.accept,PartialSearch.event]; rfl
  rw [he]
  apply le_trans (StoredParity.high_uniform (cutoff k)
    (liftObserver (native k) N (publicSamples k) D) s ((φ + phase k z) s)
    (wideRadius k) (retries k))
  unfold overhead Reduction.loss
  have h : 2 ^ cutoff k ≤ narrowPrecision k + GSWOneCircular.weight k := Nat.le_add_left _ _
  gcongr

noncomputable def part (L : List (Equation k)) (z : Batch k) :=
  expectation ($ᵗ Secret k) fun s ↦ if Holds k L s then response k (readout k D) φ s z else 0

theorem close (L : List (Equation k)) (z : Batch k) :
    |part k D φ L z - restricted k (readout k D) φ L z| ≤ overhead M k := by
  rw [part,restricted,← SquaredBias.expectation_sub]
  apply bounded
  intro s
  split
  · rw [signalPart,sub_sub_cancel]
    exact blur k D φ s z
  rw [sub_self,abs_zero]
  exact (abs_nonneg _).trans (blur k D φ s z)

theorem unconditional (z : Batch k) :
    part k D φ [] z = Leakage.gap k φ (fun X ↦ readout k D (X + z)) := by
  simp only [part,Leakage.gap,Holds,List.not_mem_nil,
    IsEmpty.forall_iff,implies_true,ite_true,response]
  exact congrArg (expectation _) (funext (translated_center k _ φ z)).symm

theorem finite {ε : ℝ} (h : ∀ z, |part k D φ [] z| ≤ ε)
    (L : List (Equation k)) (hl : ∀ a ∈ L, Admissible k a) (z : Batch k) :
    |part k D φ L z| ≤ (ε + overhead M k) + overhead M k := by
  have hu (w) : |restricted k (readout k D) φ [] w| ≤ ε + overhead M k := by
    have hv := close k D φ [] w
    have ht := h w
    rw [abs_le] at *
    constructor <;> linarith
  have hi := intersection k (readout k D) φ hu L hl z
  have hc := close k D φ L z
  rw [abs_le] at *
  constructor <;> linarith

theorem ordinary (z : Batch k) :
    part k D 0 [] z = advantageAt k (readout k D) z := by
  rw [unconditional,Leakage.gap,advantageAt]
  unfold centered atSecret
  simp only [Pi.zero_apply,add_zero,SquaredBias.expectation_sub,expectation_const,mean_add,
    source,Pair.instanceDraw,Span.bind_E,expectation_pure]
  refine congrArg₂ (· - ·) ?_ rfl
  apply congrArg (expectation _)
  funext s
  rw [Public.swap]

theorem simultaneous (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun j ↦ ENNReal.ofReal (ε j)) ∧
      ∀ j (O : ViewObserver j), Mixture (wires j) O (P.eval j) →
        ∀ L, (∀ a ∈ L, Admissible j a) → ∀ z, |part j O 0 L z| ≤ ε j := by
  obtain ⟨ε,he,hu⟩ := Leakage.uniform hl P
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add he native_overhead_negligible)
    native_overhead_negligible,?_⟩
  intro j O ho L hL z
  apply finite j O 0 _ L hL z
  intro y
  rw [ordinary]
  exact mixed j (hu j) O ho y

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice
