import FormalProof4FHE.LWE.GSWOneCircularDiscGroupsComparison

/-! # The uniform cost after permuting the positions -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.DiscTangent
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open ExposedGroups (positions clear)
open scoped ComplexConjugate
open DiscChecks (charge kept Discount)
open DiscChecks (combination)
open CleanTrials (fraction probe)

/-! ## The uniform price under a cap on the unreported positions -/

section

theorem ratio (N a n : ℕ) {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1)
    (ha : (a:ℝ) ≤ q*N) :
    (a.choose n:ℝ) ≤ q^n * N.choose n := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : a < n+1
    · rw [Nat.choose_eq_zero_of_lt hn,Nat.cast_zero]
      positivity
    have hh : a ≤ N := by
      exact_mod_cast ha.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hu)
    have h : ((a-n:ℕ):ℝ) ≤ q*((N-n:ℕ):ℝ) := by
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
      linarith only [ha,mul_le_of_le_one_left (Nat.cast_nonneg n) hu]
    refine le_of_mul_le_mul_right (a := (↑(n+1:ℕ):ℝ)) ?_ (by positivity)
    rw [mul_assoc,← Nat.cast_mul,← Nat.cast_mul,Nat.choose_succ_right_eq,
      Nat.choose_succ_right_eq,Nat.cast_mul,Nat.cast_mul,pow_succ]
    exact (mul_le_mul ih h (by positivity) (by positivity)).trans_eq (by ring)

section
variable (k r : ℕ) {n : ℕ}
local notation "Obs" => HelperEntropy.Observation k
local notation "bag" => HelperEntropy.Observation k → Finset (Fin (dimension k))
local notation "Grid" => Fin n × Fin (2*(k+1)^4) ↪ Fin (dimension k)
local notation "Seq" => Fin n ↪ Fin (dimension k)
local notation "Where" => Finset (Fin n)
local notation "N" => dimension k
local notation "Perms" => Equiv.Perm (Fin (dimension k))

def Capped (q : ℝ) (B : bag) := ∀ y, ((N-(B y).card:ℕ):ℝ) ≤ q*N

theorem one {B : bag} {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (hc : Capped k q B)
    (j : Seq) (T : Where) (y : Obs) :
    (𝔼 σ : Perms, DiscChecks.check k B T (j.trans σ.toEmbedding) y) ≤ q^T.card := by
  have he := UniformMarks.average (fun S ↦ clear k S (B y)) (T.map j) (Finset.card_map _)
  simp only [Finset.map_map] at he
  unfold DiscChecks.check
  rw [he,ActiveSet.subtype_mean]
  change CleanTrials.rate (probe k (n := T.card) B) y ≤ _
  have hn : T.card ≤ N := by
    simpa only [Finset.card_map,Fintype.card_fin] using (T.map j).card_le_univ
  have hh : 0 < ((N).choose T.card:ℝ) := by exact_mod_cast Nat.choose_pos hn
  rw [fraction,div_le_iff₀ hh]
  exact ratio _ _ _ hq hu (hc y)

theorem mean {B : bag} {q β θ : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1)
    (hc : Capped k q B) (hd : Discount β θ) (j : Seq) (T : Where) :
    (𝔼 σ : Perms, 𝔼 y, charge k β θ B T (j.trans σ.toEmbedding) y) ≤
      (β+θ*q)^T.card := by
  let L := fun (f : (Seq) → Obs → ℝ) ↦ 𝔼 σ : Perms, 𝔼 y, f (j.trans σ.toEmbedding) y
  have hl (f h : (Seq) → Obs → ℝ) :
      L (fun x y ↦ β*f x y + θ*h x y) = β*L f + θ*L h := by
    simp only [L,Finset.expect_add_distrib,← Finset.mul_expect]
  refine le_trans (combination L (kept k B) hd.first hd.second hl T (C := 1) (q := q) ?_)
    (one_mul _).le
  intro U _
  rw [DiscChecks.exact_check,one_mul]
  unfold L
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun y _ ↦ one k hq hu hc j U y

theorem average {B : bag} {q β θ : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1)
    (hc : Capped k q B) (hd : Discount β θ) (e : Grid) (T : Where) :
    (𝔼 σ : Perms, DiscChecks.uniform k (e.trans σ.toEmbedding) (charge k β θ B T)) ≤
      (β+θ*q)^T.card := by
  unfold DiscChecks.uniform
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun u _ ↦
    mean k hq hu hc hd (ExposedGroups.selected k e u) T

end

end

/-! ## Separating the cost of the projected comparison -/

section
variable (k r : ℕ) {n : ℕ}
local notation "bag" => HelperEntropy.Observation k → Finset (Fin (dimension k))
local notation "Grid" => Fin n × Fin (2*(k+1)^4) ↪ Fin (dimension k)
local notation "Where" => Finset (Fin n)
local notation "fee" => IntervalFifteen.price k
local notation "K" => (k+1)
local notation "toll" => IntervalBits.loss k (width (FreeSet.index k))
local notation "Perms" => Equiv.Perm (Fin (dimension k))

noncomputable def projectionError (ε : ℝ) := ε + ((K:ℕ):ℝ) * (ε + fee ε)

noncomputable def price (β θ ε : ℝ) (B : bag) (T : Where) (e : Grid) :=
  5*toll + 2^r * FourProbe.cost k (DiscGroups.price k β θ ε e B T)

noncomputable def bound (ε u : ℝ) :=
  2^r * (PhaseTrials.error k (projectionError k ε) + PhaseTrials.factor k * u)

theorem identity (β θ ε : ℝ) (B : bag) (T : Where) (e : Grid) :
    price k r β θ ε B T e ≤
      bound k r ε (DiscChecks.uniform k e (charge k β θ B T)) := by
  have h := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := r) (by norm_num : (1:ℝ) ≤ 2))
    (show 0 ≤ 5*toll by unfold IntervalBits.loss Reduction.loss; positivity)
  unfold bound PhaseTrials.error PhaseTrials.factor price FourProbe.cost FourProbe.one
    DiscGroups.price DiscGroups.overhead projectionError
  push_cast
  linarith only [h]

theorem price_average {B : bag} {q β θ : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1)
    (hc : Capped k q B) (hd : Discount β θ) (e : Grid) (T : Where) (ε : ℝ) :
    (𝔼 σ : Perms, price k r β θ ε B T (e.trans σ.toEmbedding)) ≤
      bound k r ε ((β+θ*q)^T.card) := by
  refine (Finset.expect_le_expect (fun σ _ ↦ identity k r β θ ε B T (e.trans σ.toEmbedding))).trans ?_
  simp only [bound,← Finset.mul_expect,Finset.expect_add_distrib,
    Finset.expect_const Finset.univ_nonempty]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (average k hq hu hc hd e T)
      (PhaseTrials.positive k))) (by positivity)

end

theorem projectionError_small {ε : ℕ → ℝ} (he : negligible (fun i ↦ ENNReal.ofReal (ε i))) :
    negligible (fun i ↦ ENNReal.ofReal (projectionError i (ε i))) := by
  have hh := scaled (Polynomial.X+1) (negligible_ofReal_add he (IntervalFifteen.price_small he))
  simpa only [projectionError,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
    using negligible_ofReal_add he hh

end FormalProof4FHE.LWE.GSWOneCircular.DiscTangent
