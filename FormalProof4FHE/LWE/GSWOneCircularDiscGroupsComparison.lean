import FormalProof4FHE.LWE.GSWOneCircularDiscGroupsSelection

/-! # A comparison priced by the uniform membership tests -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.DiscGroups
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (amount)
open ExposedGroups (Records)

open OuterLWE (value predicted)
open PhaseGroups (Keeps)
open ExposedGroups (positions)
open LabeledProjection (Simulates)
open FreeSet (aux)
open scoped ComplexConjugate
open DiscChecks (charge Discount)
open DyadicProbe (Root wave)

/-! ## Averaging a complex estimate over the projection coins -/

section
variable {U X Y : Type} [Fintype U] [Fintype X] [Fintype Y]

theorem weighted (μ : ProbComp Y) (f g : U → X → Y → ℝ) (w : U → X → ℂ)
    {c d : ℝ} (h : ∀ y ∈ support μ,
      ‖𝔼 u, 𝔼 x, w u x * (f u x y:ℂ)‖ ≤ c * (𝔼 x, 𝔼 u, g u x y) + d) :
    ‖𝔼 u, 𝔼 x, w u x * (expectation μ (f u x):ℂ)‖ ≤
      c * (𝔼 x, 𝔼 u, expectation μ (g u x)) + d := by
  let p (y : Y) := (probOutput μ y).toReal
  have he (u : U) (x : X) :
      w u x * (expectation μ (f u x):ℂ) =
        ∑ y, (p y:ℂ) * (w u x * (f u x y:ℂ)) := by
    simp only [expectation,Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum,p]
    exact Finset.sum_congr rfl fun y _ ↦ mul_left_comm _ _ _
  simp only [he,Finset.expect_sum_comm,← Finset.mul_expect]
  refine (norm_sum_le _ _).trans ?_
  have hb (y : Y) :
      ‖(p y:ℂ) * 𝔼 u, 𝔼 x, w u x * (f u x y:ℂ)‖ ≤ p y * (c * (𝔼 x, 𝔼 u, g u x y) + d) := by
    by_cases hy : y ∈ support μ
    · have hn : 0 ≤ p y := ENNReal.toReal_nonneg
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hn]
      exact mul_le_mul_of_nonneg_left (h y hy) hn
    simp [p,probOutput_eq_zero_of_not_mem_support hy]
  refine (Finset.sum_le_sum fun y _ ↦ hb y).trans_eq ?_
  have hd := expectation_const μ d
  unfold expectation at hd
  simp only [p,mul_add,Finset.sum_add_distrib,hd,expectation,Finset.expect_sum_comm,
    ← Finset.mul_expect]
  rw [Finset.mul_sum]
  exact congrArg (· + d) (Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _)

end

/-! ## A common bound using only the uniform charge -/

section
variable (k r : ℕ) {n : ℕ}
local notation "wire" => StoredParity.Circuit.wires k
local notation "Obs" => HelperEntropy.Observation k
local notation "µ" => noise k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "bag" => HelperEntropy.Observation k → Finset (Fin (dimension k))
local notation "All" => Fin n → Fin (2*(k+1)^4)
local notation "Grid" => Fin n × Fin (2*(k+1)^4) ↪ Fin (dimension k)
local notation "Where" => Finset (Fin n)
local notation "liftKey" t:arg e:arg u:arg =>
  FreshSphere.flip t (positions k (ExposedGroups.selected k e u))
local notation "fee" => IntervalFifteen.price k
local notation "Rot" => Fin (dimension k) → Fin (2^(r+1))
local notation "δ" θ:arg => DiscClip.slack (2^(r+1)) θ
local notation "K" => (k+1)
local notation "decay" => (1/2:ℝ)^width (FreeSet.index k)
local notation "draw" => OuterLWE.draw k (noise k) (FreeSet.index k) (aux k)

noncomputable def overhead (ε : ℝ) := ε + (((K:ℕ):ℝ) * (ε + fee ε) + 3*decay)

theorem overhead_nonneg {ε : ℝ} (he : 0 ≤ ε) : 0 ≤ overhead k ε := by
  unfold overhead IntervalFifteen.price FreshEntropy.loss
  positivity

noncomputable def price (β θ ε : ℝ) (e : Grid) (B : bag) (T : Where) :=
  overhead k ε + ((K:ℕ):ℝ) * DiscChecks.uniform k e (charge k β θ B T)

theorem price_nonneg {β θ ε : ℝ} (he : 0 ≤ ε) (hc : Discount β θ)
    (e : Grid) (B : bag) (T : Where) : 0 ≤ price k β θ ε e B T := by
  refine add_nonneg (overhead_nonneg k he) (mul_nonneg (Nat.cast_nonneg _) ?_)
  exact Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦
    (DiscChecks.charge_bound k hc _ _ _ _).1

variable {a θ ε : ℝ} (hk : PhaseBudget.Ready k a) (hn : PhaseBudget.Fits k n)
    (hs : DyadicProbe.Separated r θ)
    (hc : Discount (2/a + DiscClip.slack (2^(r+1)) θ) θ)
    {T : Finset (Fin n)} (ht : T.card + amount k ≤ n)
    (e : Fin n × Fin (2*(k+1)^4) ↪ Fin (dimension k))
    (t : Bits (dimension k)) {B : HelperEntropy.Observation k → Finset (Fin (dimension k))}
    {F : ViewObserver k} {D : (Fin n → Fin (2*(k+1)^4)) → ViewObserver k}
    (hg : Keeps k e B F D)
    {b c : ℕ} (he : 0 ≤ ε) (hu : ∀ F : ViewObserver k, Mixture (wires k) F c → Simulates k F ε)
    {P : Fin (dimension k) → ViewObserver k}
    (hr : Records k P B) (hd : ∀ i, Mixture (wires k) (P i) b) (h₀ : n*(b+2) ≤ c)

include hk hn hs hc ht hg he hu hr hd h₀ in
theorem projected {ω : ℂ} (hw : Root r ω) (Z : (Rot) → Obs) :
    ‖𝔼 u, DyadicProbe.read k r ω (liftKey t e u)
      (fun x ↦ predicted k draw (D u) (liftKey t e u) (Z x))‖ ≤
      ((K:ℕ):ℝ) * (DiscChecks.uniform k e (charge k (2/a + δ θ) θ B T) +
        (ε + fee ε)) + 3*decay := by
  let f := fun (u : All) (x : Rot) (Y : Bits (dimension k) → Obs) ↦
    PairBalance.test k (D u) (Y (liftKey t e u) + Z x)
  let g := fun (u : All) (x : Rot) (Y : Bits (dimension k) → Obs) ↦
    charge k (2/a + δ θ) θ B T (ExposedGroups.selected k e u) (Y (liftKey t e u) + Z x)
  refine (weighted draw f g (fun u x ↦ wave k r ω (liftKey t e u) x)
    (point k r hk hn hw hs hc T e t B F D hg Z)).trans ?_
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl
  exact Finset.expect_le Finset.univ_nonempty fun x _ ↦
    DiscChecks.projected k e t (Z x) hk.1 he hu hr hd ht h₀ hc

include hk hn hs hc ht hg he hu hr hd h₀ in
theorem comparison (hD : ∀ u, Mixture wire (D u) c) (z : Obs) :
    |𝔼 u, (value k µ (D u) (liftKey t e u) z - score fair (D u))| ≤
      2^r * FourProbe.cost k (price k (2/a + δ θ) θ ε e B T) := by
  refine DyadicProbe.compare k r (fun u ↦ liftKey t e u) D ?_
    (price_nonneg k he hc e B T) z
  intro j ℓ y ω hw v
  let Z := fun x ↦ y + DyadicProbe.add k r j ℓ x v
  let view₀ := fun u ↦ DyadicProbe.read k r ω (liftKey t e u)
    (fun x ↦ value k µ (D u) (liftKey t e u) (Z x))
  let H := fun u ↦ DyadicProbe.read k r ω (liftKey t e u)
    (fun x ↦ predicted k draw (D u) (liftKey t e u) (Z x))
  have hh := projected k r hk hn hs hc ht e t hg he hu hr hd h₀ hw Z
  have hb : ‖(𝔼 u, view₀ u) - 𝔼 u, H u‖ ≤ ε := by
    rw [← Finset.expect_sub_distrib]
    refine (PhasePacking.norm_average _).trans (Finset.expect_le Finset.univ_nonempty fun u _ ↦ ?_)
    exact DyadicProbe.continuity k r ω hw _ _ _ fun x ↦ hu _ (hD u) _ _
  refine (norm_le_norm_sub_add (𝔼 u, view₀ u) (𝔼 u, H u)).trans ((add_le_add hb hh).trans_eq ?_)
  unfold price overhead
  ring

end

end FormalProof4FHE.LWE.GSWOneCircular.DiscGroups
