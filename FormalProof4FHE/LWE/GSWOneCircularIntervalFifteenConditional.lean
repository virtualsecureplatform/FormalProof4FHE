import FormalProof4FHE.LWE.GSWOneCircularIntervalFifteenTangent

/-! # Average absolute gaps from uniform for both stored experiments -/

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

/-! ## Conditional comparison to the joint uniform stored view -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "view" => StoredParity.Circuit.View k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "S" => StoredParity.Circuit.wires k
local notation "mark" => stamp (native k) (publicSamples k)
local notation "pureD" f:arg => fun X ↦ (pure (f X) : ProbComp Bool)
local notation "µ" => noise k
local notation "β" => (1/2:ℝ)^width (FreeSet.index k)
local notation "D₀" => aux k
local notation "idealView" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)
local notation "zeroView" => GSWOneCircular.zero (native k) (dimension k) (publicSamples k) (noise k)

local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k

noncomputable def bias (Z : Move) (F : offer) :=
  𝔼 s, |law k µ Z s F - score idealView F|

noncomputable def price (ε : ℝ) := FreshEntropy.loss k * (ε + β)

theorem conditional (hk : FreeSet.Ready k) {b : ℕ} (hb : FreeSet.Fits k b)
    {f : view → Bool} (hf : Builds S {f} b) {ε : ℝ} (hc : Close k µ (pureD f) D₀ ε) :
    bias k mark (pureD f) ≤ restoration k + price k ε ∧
      bias k 0 (pureD f) ≤ price k ε := by
  obtain ⟨T,A,ht,ha,hl,he⟩ := FreeSet.supply_of_gates k hk hb hf
  let _ : Nonempty A := ha.to_subtype
  constructor
  · refine ProjectedBatch.restore k µ he _ hc (fun s ↦ law k µ mark s (pureD f)) (center k) ?_
    exact fun a ↦ restore k hk.1 a.val T (hl _ a.property) f ht
  rw [← zero_add (price k ε)]
  refine ProjectedBatch.restore k µ he _ hc (fun s ↦ law k µ 0 s (pureD f)) (fun _ ↦ 0) ?_
  intro a
  simp [law,value]

def fixed (Z : Move) (s : Ks) : ProbComp (view) :=
  (fun X ↦ storeTranscript (native k) (p := pub) (X+Z s)) <$> Tangent.Twin.fixed µ M s

theorem fixed_score (Z : Move) (s : Ks) (F : offer) :
    score (fixed k Z s) F = law k µ Z s F := by
  simp only [score,fixed,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,LawfulMonad.pure_bind,
    law,run,liftObserver]

theorem pure_bound {F : offer} {b : ℕ} (hf : Mixture S F b) (Z : Move) {δ : ℝ}
    (h : ∀ f : view → Bool, Builds S {f} b → bias k Z (pureD f) ≤ δ) : bias k Z F ≤ δ := by
  let _ : Fintype (view) := Fintype.ofEquiv _ (encoding g N pub).symm
  obtain ⟨f,hf,he⟩ := NativeHints.for_labels (fun _ : Ks ↦ ()) (fun _ ↦ F) (fun _ ↦ hf)
    (fun _ ↦ fixed k Z) (fun _ _ ↦ idealView)
  simp only [fixed_score] at he
  exact he.trans (h _ (hf ()))

theorem compare (F : offer) :
    advantage g N pub µ F ≤ bias k mark F + bias k 0 F := by
  change |score realView F - score zeroView F| ≤ _
  rw [real_law,zero_law]
  have h (Z : Move) : |(𝔼 s, law k µ Z s F) - score idealView F| ≤ bias k Z F := by
    rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty (score idealView F),
      ← Finset.expect_sub_distrib]
    exact Finset.abs_expect_le _ _
  exact (abs_sub_le _ (score idealView F) _).trans
    (add_le_add (h _) ((abs_sub_comm _ _).le.trans (h _)))

end

/-! ## Negligible loss for the original reusable interval distribution -/

section

theorem half_small : negligible (fun i ↦ ENNReal.ofReal
    (NativeHalf.loss (radiusAt i) (retries i) (dimension i))) := by
  have hh := OuterLWE.small (x := fun i ↦ dimension i + 1) (by
    intro i
    exact (Nat.le_mul_of_pos_right _ (show 0 < (i+1)^4 by positivity)).trans
      (Nat.le_mul_of_pos_left _ (by unfold OuterLWE.padding; positivity)))
  refine negligible_of_le (fun i ↦ ?_) hh
  apply ENNReal.ofReal_le_ofReal
  unfold NativeHalf.loss Reduction.loss
  rw [Nat.cast_add,Nat.cast_one]
  refine le_mul_of_one_le_left (by positivity) ?_
  have h : 0 < count i := Fin.pos (publicColumn (native i)
    (n := dimension i) (NativePublic.first i))
  exact_mod_cast h

theorem restoration_small : negligible (fun i ↦ ENNReal.ofReal (restoration i)) := by
  have h := DiscreteGaussianTail.half_pow_negligible
  have ht := negligible_ofReal_add (negligible_ofReal_add h h) (negligible_ofReal_add half_small half_small)
  have hm := scaled rowPolynomial (scaled ((Polynomial.X+1)^2) ht)
  simpa only [restoration,NativeParity.bound,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_one,rowPolynomial_eval,← two_mul] using! negligible_ofReal_add hm h

theorem price_small {ε : ℕ → ℝ} (he : negligible (fun i ↦ ENNReal.ofReal (ε i))) :
    negligible (fun i ↦ ENNReal.ofReal (price i (ε i))) := by
  have ht := scaled rowPolynomial (scaled ((Polynomial.X+1)^2)
    (negligible_ofReal_add he FreeSet.decay))
  simpa only [price,FreshEntropy.loss,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_one,rowPolynomial_eval,mul_assoc,← two_mul,mul_left_comm (2:ℝ)]
    using! negligible_ofReal_add ht ht

end

end FormalProof4FHE.LWE.GSWOneCircular.IntervalFifteen
