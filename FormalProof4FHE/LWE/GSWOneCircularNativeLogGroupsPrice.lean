import FormalProof4FHE.LWE.GSWOneCircularNativeLogGroupsLayout

/-! # A polynomial bound for the native LWE comparison -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeLogGroups
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

open NativeShort (ratio)
open Switch.Slice.Partial.Graph.Owners.Combined.Active (size_eq)

/-! ## Distance estimates on the occupied positions -/

section

variable {c n D : ℕ}
local notation "L" => side c n
local notation "B" => groups c n
local notation "M" => (free c n+1)
local notation "Q" => slots c n

theorem dimension_bound (h : L^3 ≤ Nat.sqrt n) (hc : 0 < c) (hD : D ≤ c*Nat.sqrt n) :
    (D:ℝ) ≤ 2*c*(L:ℝ)*M := by
  have ht := (cover h hc).2.2.2.2.2
  have he : D ≤ 2*c*L*M := by
    refine hD.trans ((Nat.mul_le_mul_left c ht).trans ?_)
    exact le_of_eq (by ring)
  exact_mod_cast he

theorem occupied (h : L^3 ≤ Nat.sqrt n) (hc : 0 < c) (hD : D ≤ c*Nat.sqrt n) :
    64*(D:ℝ)*(1+Real.log (Q+1)) ≤ B*(M:ℝ) ∧
      (D:ℝ)^2 ≤ (2*(c:ℝ))^2 * Q := by
  obtain ⟨_,_,_,hn,_,_⟩ := cover h hc
  have ht := dimension_bound h hc hD
  constructor
  · have hl : 128*(c:ℝ)*(1+Real.log (Q+1)) ≤ L := by
      refine le_trans ?_ (side_low c n)
      gcongr
    have hu := Real.log_nonneg (show 1 ≤ (Q:ℝ)+1 by simp)
    calc
      _ ≤ 64*(2*c*(L:ℝ)*M)*(1+Real.log (Q+1)) := by gcongr
      _ = (128*(c:ℝ)*(1+Real.log (Q+1))) * L * M := by ring
      _ ≤ (L:ℝ)*L*M := by gcongr
      _ = _ := by rw [groups,Nat.cast_pow,sq]
  · refine (pow_le_pow_left₀ (by positivity) ht 2).trans ?_
    rw [slots_eq]
    push_cast
    exact le_of_eq (by ring)

theorem raw (h : L^3 ≤ Nat.sqrt n) (hc : 0 < c) (hD : D ≤ c*Nat.sqrt n)
    (r : (Fin B → Bits (free c n)) → ℕ)
    (hr : ∀ u, (Q:ℝ)-2*r u = NativeBalance.total u) :
    (𝔼 u, ratio n (r u)^D) ≤ Real.exp (2*D/M) * (2+Real.exp (1+16*(2*(c:ℝ))^2)) := by
  obtain ⟨hm,hb,hp,_,he,_⟩ := cover h hc
  obtain ⟨ht,hs⟩ := occupied h hc hD
  refine NativeBalance.padded r hr ?_ ?_ ?_ ?_ ?_ ht hs
  · unfold slots
    push_cast
    rfl
  · exact_mod_cast hp
  · exact_mod_cast he
  · exact_mod_cast hb
  · exact_mod_cast hm

end

/-! ## The padding cost grows at most polynomially -/

section

variable {c n D : ℕ}
local notation "L" => side c n
local notation "M" => (free c n+1)

def degree (c : ℕ) := 4*c*(128*c+1)

theorem exponent_le (h : L^3 ≤ Nat.sqrt n) (hc : 0 < c) (hD : D ≤ c*Nat.sqrt n) :
    Real.exp (2*D/M) ≤ Real.exp (degree c) * ((n:ℝ)+1)^degree c := by
  have he : 2*(D:ℝ)/M ≤ 4*c*(L:ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith [dimension_bound h hc hD]
  calc
    _ ≤ Real.exp (4*c*(L:ℝ)) := Real.exp_le_exp.mpr he
    _ ≤ Real.exp (4*c*((128*(c:ℝ)+1)*(1+Real.log (n+1)))) := by
      rw [Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (side_high c n) (by positivity)
    _ = Real.exp (degree c + degree c * Real.log (n+1)) := by
      congr 1
      unfold degree
      push_cast
      ring
    _ = _ := by rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log (by positivity)]

theorem uniform_bound {c : ℕ} (hc : 0 < c) :
    ∃ (a e : ℕ), ∀ᶠ n : ℕ in atTop, ∀ D, D ≤ c*Nat.sqrt n →
      ∀ r : (Fin (groups c n) → Bits (free c n)) → ℕ,
      (∀ u, (slots c n:ℝ)-2*r u = NativeBalance.total u) →
      (𝔼 u, ratio n (r u)^D) ≤ ((a*(n+1)^e:ℕ):ℝ) := by
  obtain ⟨a,ha⟩ := exists_nat_ge (Real.exp (degree c) * (2+Real.exp (1+16*(2*(c:ℝ))^2)))
  refine ⟨a,degree c,?_⟩
  filter_upwards [side_small c] with n hn
  intro D hD r hr
  refine (raw hn hc hD r hr).trans ?_
  calc
    _ ≤ Real.exp (degree c) * ((n:ℝ)+1)^degree c * (2+Real.exp (1+16*(2*(c:ℝ))^2)) :=
      mul_le_mul_of_nonneg_right (exponent_le hn hc hD) (by positivity)
    _ ≤ _ := by
      rw [mul_right_comm]
      push_cast
      exact mul_le_mul_of_nonneg_right ha (by positivity)

end

/-! ## The native small dimension meets the hypotheses -/

section

noncomputable def blocks (k : ℕ) := groups 486 (dimension k)

noncomputable def axes (k : ℕ) := free 486 (dimension k)

theorem blocks_le (k : ℕ) :
    (blocks k:ℝ) ≤ ((128*486+1)*(1+Real.log (dimension k+1)))^2 := by
  rw [blocks,groups,Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast side_high 486 (dimension k)) _

theorem grows : Tendsto dimension atTop atTop := by
  refine tendsto_atTop_mono (f := id) ?_ tendsto_id
  intro i
  rw [size_eq]
  exact ((Nat.le_succ i).trans (Nat.le_self_pow (by decide) _)).trans
    (Nat.le_mul_of_pos_left _ (by decide))

theorem small {k : ℕ} (hk : 9 ≤ k) :
    dimension (atRoot k) ≤ 486 * Nat.sqrt (dimension k) := by
  refine (NativeInterior.scale_bound k hk).trans ?_
  rw [mul_assoc,Nat.mul_le_mul_left_iff (by decide),Nat.le_sqrt,size_eq]
  calc
    _ = (k+1)^4 * (Nat.sqrt k * Nat.sqrt k) := by ring
    _ ≤ (k+1)^4 * (k+1) :=
      Nat.mul_le_mul_left _ ((Nat.sqrt_le k).trans (Nat.le_succ k))
    _ ≤ _ := by rw [← pow_succ]; exact Nat.le_mul_of_pos_left _ (by decide)

theorem layouts :
    ∀ᶠ k in atTop, Nonempty (NativeXor.Layout (dimension k) (blocks k) (axes k)) := by
  filter_upwards [grows.eventually (side_small 486)] with i hi
  obtain ⟨_,_,_,hle,_,_⟩ := cover hi (by decide)
  apply Function.Embedding.nonempty_of_card_le
  simpa [slots,sq,blocks,axes] using hle

theorem price_bound :
    ∃ J : Polynomial ℕ, ∀ᶠ k in atTop,
      ∀ r : (Fin (blocks k) → Bits (axes k)) → ℕ,
        (∀ u, (slots 486 (dimension k):ℝ)-2*r u = NativeBalance.total u) →
        (𝔼 u, ratio (dimension k) (r u)^(dimension (atRoot k))) ≤ J.eval k := by
  obtain ⟨a,e,ha⟩ := uniform_bound (c := 486) (by decide)
  refine ⟨Polynomial.C a * (Tangent.Clique.Direct.Flip.Original.size+1)^e,?_⟩
  filter_upwards [grows.eventually ha,eventually_ge_atTop 9] with i hi hk
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_one,Tangent.Clique.Direct.Flip.Original.size_eq]
  exact hi _ (small hk)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeLogGroups
