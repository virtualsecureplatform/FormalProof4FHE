import FormalProof4FHE.LWE.GSWOneCircularHintSlicesLocal

/-! # A mean-rank estimate for a single hidden hint and the stored key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HintSlices
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux index)
open IntervalTriangle (Table)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open PairSyndrome (hint)

open SingleHint (Fits Tests Admissible)
open HiddenHint (success)
open HintRank (dimensionOf)
open Tangent.Clique.Direct.Flip.Original (size)

/-! ## Bounding the total prediction bias using local rank -/

section

/-! ## Covering the hint distribution at a cost proportional to local rank -/

section
variable (k : ℕ)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "Joint" => Bits (Nat.choose (aux k) 2) → Table k → ProbComp Bool
local notation "SliceAt" u:arg => Bits u → Bits (Nat.choose (aux k) 2)

def Cover (u : ℕ) (c : Col) (D : Joint) (r : ℝ) :=
  ∀ f : Rows → ℝ, (∀ h, 0 ≤ f h) →
    ∃ H : SliceAt u, Valid k H ∧
      (𝔼 h, f h) * (1 + rank k c D H) ≤ r * (𝔼 x, f (H x))

theorem finite (u : ℕ) (c : Col) {D : Joint} {p : ℕ} (hd : Fits k D p)
    {δ r : ℝ} (h₀ : 0 ≤ δ) (hr : 0 ≤ r) (hb : Bound k u p δ)
    (h : Cover k u c D r) :
    |success k c D - 1/2| ≤ r*δ := by
  let f (h : Rows) := |gap k h (reaction k c D h)|
  obtain ⟨H,hh,hf⟩ := h f (fun _ ↦ abs_nonneg _)
  have hj : (𝔼 x, f (H x)) ≤ (1+(rank k c D H:ℝ))*δ := by
    refine (diagonal k c hd hb hh).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) h₀
  apply (predict k c D).trans
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 1 + (rank k c D H:ℝ))
  exact hf.trans ((mul_le_mul_of_nonneg_left hj hr).trans_eq (by ring))

end

theorem secure (u : ℕ → ℕ) (hl : OuterLWE.Secure index u) (P Q : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i, ∀ c D, Fits i D (P.eval i) → Cover i (u i) c D (Q.eval i : ℕ) →
        |success i c D - 1/2| ≤ δ i := by
  obtain ⟨ε,he,hb⟩ := lwe u hl P
  have hq : negligible (fun i ↦ ENNReal.ofReal (max (ε i) 0)) := by
    simpa only [ENNReal.ofReal_max,ENNReal.ofReal_zero,max_eq_left zero_le] using he
  refine ⟨_,scaled Q hq,fun i c D hd hc ↦ ?_⟩
  exact finite i (u i) c hd (le_max_right (ε i) 0) (Nat.cast_nonneg _)
    (fun H hh F hf ↦ (hb i H hh F hf).trans (le_max_left _ _)) hc

end

/-! ## Using only the mean rank for a distribution of groups of hints -/

section

/-! ## A mean-rank criterion -/

section
variable (k : ℕ)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "Joint" => Bits (Nat.choose (aux k) 2) → Table k → ProbComp Bool

theorem average {u : ℕ} (c : Col) (D : Joint) {A : Type} [Fintype A] [Nonempty A]
    (H : A → Bits u → Rows) (hv : ∀ a, Valid k (H a))
    (hm : ∀ f : Rows → ℝ, (𝔼 a, 𝔼 x, f (H a x)) = 𝔼 h, f h)
    {r : ℝ} (hr : (𝔼 a, (1+(rank k c D (H a):ℝ))) ≤ r) :
    Cover k u c D r := by
  intro f hf
  let m := 𝔼 h, f h
  have hn : 0 ≤ m := Finset.expect_nonneg (fun h _ ↦ hf h)
  have hh : (𝔼 a, (m*(1+rank k c D (H a)) - r*(𝔼 x, f (H a x)))) ≤ 0 := by
    rw [Finset.expect_sub_distrib,← Finset.mul_expect,← Finset.mul_expect,hm,sub_nonpos]
    exact (mul_le_mul_of_nonneg_left hr hn).trans_eq (mul_comm _ _)
  obtain ⟨a,_,ha⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hh
  exact ⟨H a,hv a,sub_nonpos.mp ha⟩

theorem spanned {u : ℕ} (c : Col) (D : Joint) {A : Type} [Fintype A] [Nonempty A]
    (H : A → Bits u → Rows) (hv : ∀ a, Valid k (H a))
    (hm : ∀ f : Rows → ℝ, (𝔼 a, 𝔼 x, f (H a x)) = 𝔼 h, f h)
    {r : ℝ} (hr : (𝔼 a, (1+(dimensionOf (reaction k c D ∘ H a):ℝ))) ≤ r) :
    Cover k u c D r := by
  apply average k c D H hv hm
  refine le_trans (Finset.expect_le_expect (fun a _ ↦ ?_)) hr
  exact add_le_add le_rfl (Nat.cast_le.mpr (test_rank k c D _))

end

end

/-! ## Security at every polynomial size under a bound on the conditional ranks -/

section

/-! ## Prediction estimates and the original stored view -/

section

def Covered (u j : ℕ → ℕ) (D : Tests) :=
  ∃ Q : Polynomial ℕ, ∀ᶠ i in atTop, ∀ h : j i < (aux i).choose 2,
    Cover i (u i) ⟨j i,h⟩ (D i) (Q.eval i : ℕ)

theorem near {u j : ℕ → ℕ} (hl : OuterLWE.Secure index u)
    (P : Polynomial ℕ) (D : Tests) (hd : Admissible P D) (hc : Covered u j D) :
    negligible (fun i ↦ ENNReal.ofReal |HiddenHint.probability i (j i) (D i) - 1/2|) := by
  obtain ⟨Q,hq⟩ := hc
  obtain ⟨δ,hn,hb⟩ := secure u hl P Q
  refine negligible_of_eventuallyLE ?_ hn
  filter_upwards [hq] with i hi
  rw [HiddenHint.probability]
  split
  · exact ENNReal.ofReal_le_ofReal (hb i _ _ (hd i) (hi _))
  simp

theorem fallible {u j : ℕ → ℕ} (hl : OuterLWE.Secure index u)
    (P : Polynomial ℕ) (D : Tests) (hd : Admissible P D) (hc : Covered u j D) :
    HiddenHint.Fallible j D := by
  have hh : TriangleWeak.Weak (fun _ ↦ 1/2) := by
    refine ⟨1,?_⟩
    filter_upwards [eventually_ge_atTop 2] with i hi
    rw [pow_one]
    linarith [show (2:ℝ) ≤ i by exact_mod_cast hi]
  exact SampleTest.transport hh (near hl P D hd hc)
    (Eventually.of_forall fun _ ↦ le_abs_self _)

theorem stored {u j : ℕ → ℕ} (hl : OuterLWE.Secure index u)
    (hu : ∀ᶠ i in atTop, u i ≤ aux i) (hj : HiddenHint.Available j)
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (hc : ∀ r, Covered u j (fun i ↦ HiddenHint.predict i (j i) r (F i))) :
    DigitSlice.Secure noise F := by
  refine (HiddenHint.compiled (BlockLWE.larger hl hu) hj P F hf).mpr fun r ↦ ?_
  exact fallible hl (FirstMask.budget (HintVote.budget r P)+1) _
    (fun i ↦ HiddenHint.built i (j i) r P _ (hf i)) (hc r)

end

end

end FormalProof4FHE.LWE.GSWOneCircular.HintSlices
