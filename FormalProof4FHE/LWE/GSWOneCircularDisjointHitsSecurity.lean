import FormalProof4FHE.LWE.GSWOneCircularDisjointHitsCover

/-! # Using disjoint bit patterns in the signed shift bound -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.DisjointHits
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit hiding combine
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open IntervalDepth (observe)
open SparseSigns (high Bound)

/-! ## Conditional advantage on a choice of fresh coordinates -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "K" => (k+1)
local notation "L" => PrecisionBudget.span k
local notation "wire" => StoredParity.Circuit.wires k
local notation "µ" => noise k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "sig" => StoredParity.signal (native k) (n := dimension k) (publicSamples k)
local notation "Rows" => Finset (Fin (dimension k))
local notation "adv" => GSWOneCircular.advantage (native k) (dimension k) (publicSamples k) (noise k)
local notation "blank" => GSWOneCircular.zero (native k) (dimension k) (publicSamples k) (noise k)
local notation "honest" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)

noncomputable def bias (D : offer) (s : Ks) :=
  |observe k µ D s (sig s) - score fair D|

theorem unit (D : offer) (s : Ks) : bias k D s ∈ Set.Icc (0:ℝ) 1 := by
  have ha : observe k µ D s (sig s) ∈ Set.Icc (0:ℝ) 1 := VoteCurve.unit _
  have hb : score fair D ∈ Set.Icc (0:ℝ) 1 := VoteCurve.unit _
  exact ⟨abs_nonneg _,abs_sub_le_iff.mpr ⟨(sub_le_self _ hb.1).trans ha.2,
    (sub_le_self _ ha.1).trans hb.2⟩⟩

theorem advantage (D : offer) : adv D ≤ (𝔼 s, bias k D s) + IntervalTriangle.baseline k D := by
  have hh : |score honest D - score fair D| ≤ 𝔼 s, bias k D s := by
    rw [IntervalDepth.real_law]
    simp_rw [IntervalDepth.real_signal]
    conv_lhs => rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty (score fair D),
      ← Finset.expect_sub_distrib]
    exact Finset.abs_expect_le _ _
  exact (abs_sub_le (score honest D) (score fair D) (score blank D)).trans
    (add_le_add hh (abs_sub_comm _ _).le)

def Fits (D : offer) (E : Equiv.Perm (Ks)) (ε : ℝ) :=
  ∀ U : Rows, U.card ≤ K^2*L →
    ∃ (T : Finset Rows) (h : ℕ) (a : Ks → Rows → Ks),
      T.Nonempty ∧ SparseSigns.Room k T h 1 ∧
      ∀ A ∈ T, ∃ B : Rows, Disjoint B U ∧ B.card ≤ L ∧
        ∀ s : Ks, Hit B (E s) → bias k D s ≤ high k s (a s A) A 0 D + ε

theorem choose {D : offer} {T : Finset Rows} {b h : ℕ} {δ : ℝ}
    (hu : Bound k b δ) (hd : Mixture wire D b) (ht : T.Nonempty)
    (hr : SparseSigns.Room k T h 1) (a : Ks → Rows → Ks) :
    ∃ A ∈ T, (𝔼 s, high k s (a s A) A 0 D) ≤ δ := by
  let _ : Nonempty T := ht.to_subtype
  have hh := hu (J := Unit) (by rw [Fintype.card_unit]; exact hr) a (fun _ _ ↦ ())
    (fun _ _ ↦ 0) (fun _ _ ↦ D) (fun _ _ ↦ hd)
  let f (A : T) := 𝔼 s, high k s (a s A.val) A.val 0 D
  have he : expectation ($ᵗ T) f ≤ δ := by
    rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
    exact hh
  obtain ⟨A,hA⟩ := RowCenter.witness _ _ _ he
  exact ⟨A.val,A.property,hA⟩

end

/-! ## Security from signed shifts on disjoint short patterns -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "K" => (k+1)
local notation "L" => PrecisionBudget.span k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Rows" => Finset (Fin (dimension k))
local notation "adv" => GSWOneCircular.advantage (native k) (dimension k) (publicSamples k) (noise k)

theorem locate {D : offer} {E : Equiv.Perm (Ks)} {ε δ : ℝ} {b : ℕ}
    (hu : Bound k b δ) (hd : Mixture wire D b) (he : 0 ≤ ε) (hf : Fits k D E ε)
    (U : Rows) (hc : U.card ≤ K^2*L) :
    ∃ B : Rows, Disjoint B U ∧ B.card ≤ L ∧
      (𝔼 s, if Hit B (E s) then bias k D s else 0) ≤ δ + ε := by
  obtain ⟨T,h,a,ht,hr,hs⟩ := hf U hc
  obtain ⟨A,ha,hg⟩ := choose k hu hd ht hr a
  obtain ⟨B,hb,hl,hv⟩ := hs A ha
  refine ⟨B,hb,hl,le_trans ?_ (add_le_add hg le_rfl)⟩
  rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty ε,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  split
  · exact hv s ‹_›
  exact add_nonneg (abs_nonneg _) he

theorem conditional {D : offer} {E : Equiv.Perm (Ks)} {ε δ : ℝ} {b : ℕ}
    (hu : Bound k b δ) (hd : Mixture wire D b) (he : 0 ≤ ε) (hf : Fits k D E ε) :
    (𝔼 s, bias k D s) ≤ ((K:ℕ):ℝ)^2*(δ+ε) + (1/2:ℝ)^K :=
  recode (b := K) (h := L) E (Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)) (unit k D)
    (locate k hu hd he hf)

theorem finite {D : offer} {E : Equiv.Perm (Ks)} {ε δ : ℝ} {b : ℕ}
    (hu : Bound k b δ) (hd : Mixture wire D b) (he : 0 ≤ ε) (hf : Fits k D E ε) :
    adv D ≤ ((K:ℕ):ℝ)^2*(δ+ε) + (1/2:ℝ)^k + IntervalTriangle.baseline k D := by
  refine (advantage k D).trans (add_le_add ?_ le_rfl)
  exact (conditional k hu hd he hf).trans
    (add_le_add le_rfl (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)))

end

theorem secure (hl : OuterLWE.Secure FreeSet.index aux)
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    {ε : ℕ → ℝ} (he : negligible (fun i ↦ ENNReal.ofReal (ε i)))
    (h : ∀ᶠ i in atTop, 0 ≤ ε i ∧ ∃ E, Fits i (F i) E (ε i)) : DigitSlice.Secure noise F := by
  obtain ⟨δ,hd,hu⟩ := SparseSigns.uniform hl P
  have hx := scaled ((Polynomial.X+1)^2) (negligible_ofReal_add hd he)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add hx DiscreteGaussianTail.half_pow_negligible)
    (IntervalTriangle.zero_private hl P F hf))
  filter_upwards [h] with i hi
  obtain ⟨hn,E,ht⟩ := hi
  rw [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,Nat.cast_pow]
  exact ENNReal.ofReal_le_ofReal (finite i (hu i) (hf i) hn ht)

theorem exact_fit (hl : OuterLWE.Secure FreeSet.index aux)
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (h : ∀ᶠ i in atTop, ∃ E, Fits i (F i) E 0) : DigitSlice.Secure noise F := by
  refine secure hl P F hf (ε := fun _ ↦ 0) ?_ (h.mono fun i hi ↦ ⟨le_rfl,hi⟩)
  simp only [ENNReal.ofReal_zero]
  exact negligible_zero

end FormalProof4FHE.LWE.GSWOneCircular.DisjointHits
