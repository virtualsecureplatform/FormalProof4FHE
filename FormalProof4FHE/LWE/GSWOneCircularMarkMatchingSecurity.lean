import FormalProof4FHE.LWE.GSWOneCircularMarkMatchingCounting

/-! # An exponential bound for graphs of sparse marked pairs -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.MarkMatching

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot smaller)
open Extrapolate (score)
open BoundedMoment
open StoredParity.Circuit (Circular)
open TFHE.NoiseBounds GSWQuadraticPreimageGSW
open NativeBias (uniform_average iid_average)
open HelperEntropy (padding modulus_split high)
open Recycle (encode rows)
open NativeTriangle (realCost correction reader raiseBatch compiled_bound)
open PrecisionGates (twoWidths twoWidths_fits)

open NativeTriangle (down low low_apply move)
open NativeShift (shifted shifted_gates)
open BareTriangle (sample output project projected observer)

open BlockChoice (countAt cells hint)
open ChoiceTable (blocks key)
open NativeTriangle (DimFamily)
open FreshSphere (order)
open SparseClique (few)
open TableShift (deviation amplify)

open MarkedCells (capacity picked covers hit Pairs Good err Stars)
open BlockChoice (Draw secret)

/-! ## An exponential tail in the size of the matching -/

section

theorem factorial (t : ℕ) : t^t ≤ 3^t * t.factorial := by
  have hh : Real.exp (t:ℝ) ≤ 3^t := by
    rw [← mul_one (t:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) t
  have he := (Real.pow_div_factorial_le_exp t (by positivity) t).trans hh
  rw [div_le_iff₀ (by positivity : (0:ℝ) < t.factorial)] at he
  exact_mod_cast he

theorem binomial (m b t : ℕ) (ht : 0 < t) (hm : 6*m ≤ t*b^2) :
    m.choose t * 2^t ≤ b^(2*t) := by
  have hu : m.choose t * t.factorial ≤ m^t := by
    rw [mul_comm,← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < t^t by positivity)
  calc
    _ ≤ m.choose t * 2^t * (3^t*t.factorial) :=
      Nat.mul_le_mul_left _ (factorial t)
    _ = m.choose t * t.factorial * (2*3)^t := by rw [mul_pow]; ring
    _ ≤ m^t * (2*3)^t := Nat.mul_le_mul_right _ hu
    _ = (6*m)^t := by rw [← mul_pow,mul_comm]
    _ ≤ (t*b^2)^t := Nat.pow_le_pow_left hm _
    _ = _ := by rw [mul_pow,pow_mul,mul_comm]

variable {r b d : ℕ} [NeZero b] (e : Fin r × Fin b ↪ Fin d) (G : Pairs d) (t : ℕ)

theorem tail (ht : 0 < t) (hm : 6*G.card ≤ t*b^2) :
    (Finset.univ.filter (difficult e G t)).card * 2^t ≤ Fintype.card (Draw r b) := by
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (NeZero.pos b) (2*t))
  rw [mul_right_comm]
  refine (Nat.mul_le_mul_right _ (count e G t)).trans ?_
  rw [mul_right_comm,mul_comm]
  exact Nat.mul_le_mul_left _ (binomial _ _ _ ht hm)

theorem small {A : Type} [Fintype A] [Nonempty A] (p : A → Prop)
    (h : (Finset.univ.filter p).card * 2^t ≤ Fintype.card A) :
    (𝔼 x, if p x then (1 : ℝ) else 0) ≤ (1/2:ℝ)^t := by
  rw [Fintype.expect_eq_sum_div_card,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,mul_one,div_pow,one_pow,div_le_div_iff₀ (by positivity)
      (by positivity),one_mul]
  exact_mod_cast h

theorem rate (ht : 0 < t) (hm : 6*G.card ≤ t*b^2) :
    (𝔼 x, if difficult e G t x then (1 : ℝ) else 0) ≤ (1/2:ℝ)^t :=
  small t _ (tail e G t ht hm)

end

/-! ## A uniform estimate for arbitrary fixed sets of table positions -/

section

variable (l k : ℕ)
local notation "d" => DimFamily.len (blocks l) k
local notation "R" => Pairs (DimFamily.len (blocks l) k)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (index_negligible)

def threshold (k : ℕ) := (k+1)/64

theorem enough {i : ℕ} (hi : 65536 ≤ i) : atRoot i ≤ threshold i := by
  unfold atRoot threshold
  by_cases hh : Nat.sqrt i ≤ 256
  · omega
  have hx : 128*(Nat.sqrt i+1) ≤ i+1 := by nlinarith [Nat.sqrt_le i]
  omega

theorem limit : negligible (fun i ↦ ENNReal.ofReal ((1/2:ℝ)^(threshold i))) := by
  refine negligible_of_eventuallyLE ?_ (index_negligible DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [eventually_ge_atTop 65536] with i hi
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one (by norm_num) (by norm_num) (enough hi))

theorem cost (h : ChoiceTable.area l k ≤ (blocks l).len k) (G : R)
    (ht : 0 < threshold k) (hm : 6*G.card ≤ threshold k * cells k l ^ 2) :
    MarkedCells.cost l k G ≤ (1/2:ℝ)^(threshold k) := by
  have : NeZero (cells k l) := ⟨by unfold cells; positivity⟩
  let e : Fin (countAt k l) × Fin (cells k l) ↪ Fin d := BlockChoice.place h
  refine le_trans ?_ (rate e G (threshold k) ht hm)
  unfold MarkedCells.cost
  refine Finset.expect_le_expect fun x _ ↦ ?_
  by_cases hg : Good l k G x
  · rw [ite_eq_left hg]
    split <;> norm_num
  have hd : difficult e G (threshold k) x := by
    intro V hv hp hc
    apply hg
    rw [Good,ChoiceTable.key_eq h]
    exact ⟨V,by unfold threshold at hv; unfold capacity; omega,hp,hc⟩
  rw [ite_eq_right hg,ite_eq_left hd]

theorem security (hl : 1 ≤ l) (ht : l ≤ 4) (h : Hard twoWidths) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (D : ViewObserver i) (G : Pairs ((blocks l).len i)),
        Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
        6*G.card ≤ threshold i * cells i l ^ 2 → (𝔼 x, err l i D x G) ≤ ε i := by
  obtain ⟨ε,he,hε⟩ := MarkedCells.security l hl ht h P
  refine ⟨_,negligible_ofReal_add he limit,?_⟩
  filter_upwards [hε,BlockChoice.ready,smaller] with i hi hr hi'
  intro D G hD hG
  exact (MarkedCells.fixed l i hi D hD G).trans (add_le_add le_rfl (cost l i
    (ChoiceTable.size_bound i l hl ht (by omega) hi').symm.le G (by unfold threshold; omega) hG))

end

end FormalProof4FHE.LWE.GSWOneCircular.MarkMatching
