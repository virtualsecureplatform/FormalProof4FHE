import FormalProof4FHE.LWE.GSWOneCircularWindowMaskSecurity

/-! # Error and circuit bounds for interval noise at any fixed reduction depth -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalLift
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open NativeBias (iid_average uniform_average)
open NativeShort (price project mat)
open HelperEntropy (exchange)
open Amplify (swapE pure_flag)
open NativeExtend (medium)
open NativeSpread (fixed uniform start risk branch output simulate shifted embed SmallCost)
open NativeResize (widen merge discrepancy)
open TFHE.NoiseBounds
open HelperEntropy (padding modulus_split high)
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open IntervalDepth (idx below keep budget budget_le split_modulus)
open IntervalCover (radiusAt)
open NativeLift (work cap cap_small mean_charge)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

/-! ## Both translations fit the reusable interval at each fixed depth -/

section

variable (t k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "J" => idx t k
local notation "U" => (2^(width k - width (idx t k)) : ℕ)
local notation "B" => radius (idx t k)
local notation "V" => modulus (idx t k)
local notation "w" => width (idx t k)
local notation "ok" => idx t k ≤ k

def first := U+N*U
def second := U*(B+N*B)

noncomputable def toll (f : ℕ → ℕ) :=
  Reduction.loss M (radiusAt k) (retries k) (f k)

noncomputable def allowance : Polynomial ℕ := (size+1)*(2*IntervalCover.poly)

theorem dominated : first t k ≤ second t k := by
  have hp : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr (by unfold radius; positivity)
  calc
    _ = U*(1+N*1) := by unfold first; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add hp (Nat.mul_le_mul_left _ hp))

theorem unit_size (hk : ok) : U * B * 2^J ≤ modulus k := by
  rw [mul_assoc,split_modulus t k hk,show V = 2^w by unfold modulus; rfl]
  apply Nat.mul_le_mul_left
  unfold radius width scale
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem shift (hk : ok) (ha : IntervalCover.Ready k) :
    second t k * 2^J ≤ allowance.eval k * radiusAt k := by
  rw [show second t k = (N+1)*(U*B) by unfold second; ring,
    mul_assoc,allowance,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,
    size_eq,Polynomial.eval_mul,Polynomial.eval_ofNat,mul_assoc (N+1) _ (radiusAt k)]
  refine Nat.mul_le_mul_left _ ((unit_size t k hk).trans ?_)
  rw [← IntervalCover.radius_factor ha]
  exact Nat.mul_le_mul_right _ (IntervalCover.factor_bounds k).2

theorem toll_bound (f : ℕ → ℕ) (hf : f k ≤ second t k) (hk : ok)
    (ha : IntervalCover.Ready k) :
    toll k f ≤ (M:ℝ) * (((allowance+2).eval k : ℕ) * (1/2:ℝ)^J) := by
  unfold toll Reduction.loss
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Polynomial.eval_add,Polynomial.eval_ofNat,Nat.cast_add,Nat.cast_ofNat,add_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num)
    (by norm_num) (hk.trans ((Nat.le_succ k).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))))
      (by norm_num))
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  have h : f k * 2^J ≤ allowance.eval k * (2 * radiusAt k + 1) :=
    (Nat.mul_le_mul_right _ hf).trans
      ((shift t k hk ha).trans (Nat.mul_le_mul_left _ (by omega)))
  exact_mod_cast h

theorem toll_small (f : ℕ → ℕ) (hf : ∀ i, f i ≤ second t i) :
    negligible (fun i ↦ ENNReal.ofReal (toll i f)) := by
  refine negligible_of_eventuallyLE ?_ (scaled rowPolynomial (scaled (allowance + 2)
    (keep t DiscreteGaussianTail.half_pow_negligible)))
  filter_upwards [below t,IntervalCover.eventually_ready] with i hi ha
  rw [rowPolynomial_eval]
  exact ENNReal.ofReal_le_ofReal (toll_bound t i f (hf i) hi ha)

noncomputable def fee (δ : ℝ) :=
  toll k (first t) + (2 * N * δ + toll k (second t))

theorem fee_small {δ : ℕ → ℝ} (h : negligible (fun i ↦ ENNReal.ofReal (δ i))) :
    negligible (fun i ↦ ENNReal.ofReal (fee t i (δ i))) := by
  have hs : negligible (fun i ↦ ENNReal.ofReal (2 * (dimension i:ℝ) * δ i)) := by
    simpa only [Polynomial.eval_mul,Polynomial.eval_ofNat,size_eq,Nat.cast_mul,Nat.cast_ofNat]
      using scaled (2 * size) h
  exact negligible_ofReal_add (toll_small t _ (dominated t))
    (negligible_ofReal_add hs (toll_small t (second t) (fun _ ↦ le_rfl)))

end

/-! ## Compiling a fixed depth of the reduction to binary LWE -/

section

variable (t k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "J" => idx (t+1) k
local notation "D" => dimension (idx (t+1) k)
local notation "W" => width k
local notation "w" => width (idx (t+1) k)
local notation "ok" => idx (t+1) k ≤ atRoot k

theorem below_root (t : ℕ) : ∀ᶠ i in atTop, idx (t+1) i ≤ atRoot i :=
  Mini.Remix.grows.eventually (below t)

theorem dim_le (ht : ok) : D ≤ dimension (atRoot k) := by
  simpa only [size_eq] using poly_mono size ht

noncomputable def gate_budget (t : ℕ) (P : Polynomial ℕ) :=
  budget t ((HelperEntropy.work P).comp (Polynomial.X^2))

theorem gate_bound {r : ℕ} (hr : r ≤ D) (P : Polynomial ℕ) (hk : atRoot k ≤ k) (ht : ok) :
    work N r M w W (P.eval k) ≤ (gate_budget t P).eval J := by
  refine le_trans ?_ ((NativeLift.work_le k P hk).trans (budget_le t (atRoot k) _))
  have hd := hr.trans (dim_le t k ht)
  have hw : w ≤ width (atRoot k) := Nat.pow_le_pow_left (Nat.succ_le_succ ht) _
  unfold work Affine.Lossy.Gates.rowCost Affine.Lossy.Gates.dotCost adder
  gcongr

theorem length_bound : M ≤ (budget (t+1) rowPolynomial).eval J :=
  (rowPolynomial_eval k).symm.le.trans (budget_le _ _ _)

theorem binary_cost (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, (∀ i, 0 ≤ δ i) ∧ negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ᶠ i in atTop, SmallCost (modulus (idx (t+1) i)) (dims (idx (t+1) i)) (count i)
        (width (idx (t+1) i))
        (work (dimension i) (dims (idx (t+1) i)) (count i) (width (idx (t+1) i))
          (width i) (P.eval i)) (medium (idx (t+1) i)) (δ i) := by
  obtain ⟨δ,hδ,h⟩ := NativeExtend.secure_at dims hd hl (budget (t+1) rowPolynomial)
    (gate_budget t P)
  refine ⟨fun i ↦ max (δ (idx (t+1) i)) 0,fun _ ↦ le_max_right _ _,?_,?_⟩
  · refine negligible_of_le ?_ (keep (t+1) hδ)
    intro i
    rw [ENNReal.ofReal_max,ENNReal.ofReal_zero]
    exact max_le le_rfl bot_le
  filter_upwards [smaller,below_root t] with i hi ht
  intro F hf
  have hh := h _ _ (length_bound t i) (fun x ↦ pure (F x)) (by
    refine ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ F,fun _ ↦ zero_le_one,by simp,
      fun _ ↦ hf.budget (gate_bound t i (hd _) P hi ht),fun _ ↦ ?_⟩
    simp)
  simp only [NativeSpread.cost_binary]
  exact hh.trans (le_max_left _ _)

end

end FormalProof4FHE.LWE.GSWOneCircular.IntervalLift
