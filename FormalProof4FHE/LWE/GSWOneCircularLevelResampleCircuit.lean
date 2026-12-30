import FormalProof4FHE.LWE.GSWOneCircularLevelResampleDistance

/-! # Polynomial circuit and precision bounds for resampling -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LevelResample
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open FreeSet (aux)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate

open OnePairPhase (Cost)

open Recycle (recycle)

/-! ## Negligible statistical error after scaling by the squared amplitude ratio -/

section
variable (k z : ℕ)
local notation "p" => modulus (FreeSet.index k)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "α₀" => 2^(width (FreeSet.index k)-6*z)
local notation "L" => 2^(5*z)

noncomputable def fee : Polynomial ℕ :=
  rowPolynomial * (rowPolynomial * (Polynomial.X+1)^4) + rowPolynomial

theorem upper :
    price k ≤ ((fee.eval k:ℕ):ℝ) * (1/2:ℝ)^(WideCenter.depth k) := by
  have hn := IntervalOrdinary.length k
  have hb : B ≤ (k+1)^4 := Nat.pow_le_pow_left (Nat.succ_le_succ (FreeSet.below_outer k)) _
  have ht : (2:ℝ)^(WideCenter.depth k) ≤ 2*(WideCenter.radius k:ℝ) + 1 := by
    have he : (2:ℝ)^(WideCenter.depth k) = (WideCenter.radius k:ℝ) := by
      unfold WideCenter.radius WideCenter.depth
      push_cast
      rfl
    linarith [Nat.cast_nonneg (α := ℝ) (WideCenter.radius k)]
  simp only [price,loss,fee,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_one,rowPolynomial_eval,Nat.cast_add,Nat.cast_mul,
    Nat.cast_one,Nat.cast_pow,add_mul]
  apply add_le_add
  · rw [div_pow,one_pow,mul_assoc,← mul_div_assoc _ 1 _,mul_one]
    exact mul_le_mul (Nat.cast_le.mpr hn)
      (div_le_div₀ (by positivity) (mul_le_mul (Nat.cast_le.mpr hn) (by exact_mod_cast hb)
        (by positivity) (by positivity)) (by positivity) ht)
      (by positivity) (by positivity)
  exact mul_le_mul (Nat.cast_le.mpr hn)
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold WideCenter.depth; omega))
    (by positivity) (by positivity)

theorem small : negligible (fun i ↦ ENNReal.ofReal (price i)) :=
  negligible_of_eventuallyLE
    (Eventually.of_forall fun i ↦ ENNReal.ofReal_le_ofReal (upper i))
    (scaled fee WideCenter.decay)

theorem scaled_price (c : ℕ) :
    ∀ᶠ i in atTop, 64 * (2:ℝ)^(17 * Query.depth c i) * price i ≤ 1 := by
  let P : Polynomial ℕ := 64 * Query.poly c ^ 17
  filter_upwards [IntervalDepth.uniform_rate (scaled P small) 0] with i hi
  rw [pow_zero,one_mul] at hi
  have hl : 64*(2:ℝ)^(17*Query.depth c i) ≤ ((P.eval i:ℕ):ℝ) := by
    rw [mul_comm 17,pow_mul]
    have hh : 2^Query.depth c i ≤ (Query.poly c).eval i := by
      have := Query.depth_upper c i
      omega
    simp only [P,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow]
    exact_mod_cast Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hh 17)
  have hp : 0 ≤ price i := by unfold price loss; positivity
  exact ((mul_le_mul_of_nonneg_right hl hp).trans (le_max_left _ _)).trans
    (hi.trans (by rw [div_le_iff₀ (by positivity)]; simp))

def Accurate := 4*((L:ℕ):ℝ)*(p:ℝ)^2 * price k ≤ ((α₀:ℕ):ℝ)^2

theorem affordable (c : ℕ) : ∀ᶠ i in atTop, Accurate i (Query.depth c i) := by
  filter_upwards [scaled_price c,LevelAmplitude.ready c] with i hi hr
  let h := 2^(width (FreeSet.index i)-6*Query.depth c i)
  have ht : modulus (FreeSet.index i) = 2^(6*Query.depth c i)*h := by
    dsimp [h]
    have := hr.1
    rw [← pow_add,Nat.add_sub_of_le (by omega)]
    unfold modulus
    rfl
  have he : 4*(2:ℝ)^(17*Query.depth c i)*price i ≤ 1 := by
    linarith only [hi]
  unfold Accurate
  rw [ht,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,mul_pow,
    ← pow_mul,← mul_assoc,mul_assoc 4,← pow_add,
    show 5*Query.depth c i + 6*Query.depth c i * 2 = 17*Query.depth c i by omega,
    mul_right_comm]
  exact mul_le_of_le_one_left (sq_nonneg _) he

end

/-! ## Public circuits for each fixed choice of mixing and interval coins -/

section
variable (k z : ℕ)
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "Tr" => IntervalTriangle.Table k
local notation "S" => IntervalTriangle.signals k
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "A₀" => adder (width (FreeSet.index k))
local notation "Coins" => Recycle.Coins (Nat.choose (aux k) 2) (Nat.choose (aux k) 2)
local notation "Tapes" => Recycle.Coins (Nat.choose (aux k) 2) (Nat.choose (aux k) 2) ×
  (Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k)))

theorem word {U : Tr → Tr} {a b : ℕ} {f : Tr → R}
    (hu : Builds S (pull U S) a) (hf : Has S w f b) :
    Has S w (fun X ↦ f (U X)) (a+b) := by
  simpa only [Has,pull,Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires,
    ← Set.range_comp,Function.comp_def] using! hu.series (hf.subst U)

theorem compose {U : Tr → Tr} {a b : ℕ} {V : Map}
    (hu : Builds S (pull U S) a) (hv : Cost k V b) :
    Cost k (fun X ↦ V (U X)) (a+b) :=
  ⟨fun i ↦ word k hu (hv.1 i),word k hu hv.2⟩

noncomputable def overhead :=
  IntervalCover.Circuit.Gates.Decode.queryPoly 0 *
    (rowPolynomial * LevelAverage.price + LevelAverage.price)

theorem batch (t : Tapes) : Builds S (pull (reroll k t) S) (overhead.eval k) := by
  have hw : p = 2^w := by unfold modulus; rfl
  have h : BatchSize S w (fun X ↦ recycle X t.1) (n*A₀) := by
    simpa only [zero_add] using! recycled hw (input («n» := d) («m» := n)) t.1
  have he : BatchSize S w (reroll k t) (n*A₀ + A₀) := by
    constructor
    · intro i j
      simp only [reroll,Prod.fst_add,add_zero]
      exact (h.mask i j).budget (Nat.le_add_right _ _)
    intro j
    simpa only [add_zero] using! plus hw (h.body j) (constant (t.2 j))
  refine (bundle he).budget ((OnePairPhase.work k _).trans ?_)
  rw [overhead,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_mul,rowPolynomial_eval]
  have := LevelAverage.price_bound k
  have := IntervalOrdinary.length k
  gcongr

theorem circuit (t : Tapes) (P : Polynomial ℕ) {V : Map} (hv : Cost k V (P.eval k)) :
    Cost k (fun X ↦ V (reroll k t X)) ((overhead + P).eval k) := by
  rw [Polynomial.eval_add]
  exact compose k (batch k t) hv

end

end FormalProof4FHE.LWE.GSWOneCircular.LevelResample
