import FormalProof4FHE.LWE.GSWOneCircularLevelResampleCircuit

/-! # Weak parity rows on a genuinely fresh interval batch -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LevelFresh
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
open Recycle (rows)
open IntervalCover (noise)
open FreeSet (aux rounds)
open ActiveSet (Full)
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate

open OnePairPhase (Cost)

open UniversalShuffle (integrate)

open LevelAverage (joint)

open LevelResample (tape reroll run distance)
open LevelAmplitude (parity)

/-! ## Transferring bounded moments from genuinely fresh rows -/

section
variable (k z : ℕ)
local notation "p" => modulus (FreeSet.index k)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "Ω" => Bits (aux k) × IntervalTriangle.Table k
local notation "Coins" => Recycle.Coins (Nat.choose (aux k) 2) (Nat.choose (aux k) 2)
local notation "Tapes" => Recycle.Coins (Nat.choose (aux k) 2) (Nat.choose (aux k) 2) ×
  (Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k)))
local notation "fresh" s:arg => Tangent.Twin.fixed
  (UniformInterval.draw (modulus (FreeSet.index k)) (WideCenter.radius k)) (Nat.choose (aux k) 2) s

variable {A : Type} [Fintype A] (μ : ProbComp A) (f : Bits (aux k) × IntervalTriangle.Table k → A → ℤ)

def coins := do
  let T ← tape k
  let a ← μ
  return (T,a)

def lift (x : Ω) (a : Tapes × A) := f (x.1,reroll k a.1 x.2) a.2

theorem test_lift (H : ℤ → ℝ) (x : Ω) :
    (expectation (coins k μ) fun a ↦ H (lift k f x a)) =
    expectation (run k x.2) fun Y ↦ expectation μ fun a ↦ H (f (x.1,Y) a) := by
  simp only [coins,run,lift,map_eq_bind_pure_comp,Function.comp_def,SeedTransform.bind,expectation_pure]

theorem abs_average {a : A → ℝ} {v : ℝ} (h : ∀ i, |a i| ≤ v) :
    |expectation μ a| ≤ v := by
  rw [abs_le]
  constructor
  · rw [← expectation_const μ (-v)]
    exact integrate _ fun i ↦ (abs_le.mp (h i)).1
  rw [← expectation_const μ v]
  exact integrate _ fun i ↦ (abs_le.mp (h i)).2

def Bounded := ∀ x a, |(f x a:ℝ)| ≤ (p:ℝ)

noncomputable def mean (s : Ks) :=
  expectation (fresh s) fun X ↦ expectation μ fun a ↦ (f (s,X) a:ℝ)

noncomputable def second (s : Ks) :=
  expectation (fresh s) fun X ↦ expectation μ fun a ↦ (f (s,X) a:ℝ)^2

theorem moved (hf : Bounded k f) (x : Ω) :
    ((expectation (coins k μ) fun a ↦ (lift k f x a:ℝ)) - mean k μ f x.1)^2 ≤
      4*(p:ℝ)^2*distance k x.1 x.2 := by
  rw [test_lift k μ f (fun t ↦ (t:ℝ)),mean,← sq_abs]
  have he := abs_expectation_sub_le_two_mul_bound_mul_tvDist (run k x.2) (fresh x.1)
    (fun Y ↦ expectation μ fun a ↦ (f (x.1,Y) a:ℝ)) (p:ℝ)
    (fun _ ↦ abs_average μ (hf _))
  refine (pow_le_pow_left₀ (abs_nonneg _) he 2).trans ?_
  rw [mul_pow,mul_pow]
  norm_num
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [sq]
  exact mul_le_of_le_one_left (tvDist_nonneg _ _) (tvDist_le_one _ _)

theorem spread (hf : Bounded k f) (x : Ω) :
    (expectation (coins k μ) fun a ↦ (lift k f x a:ℝ)^2) ≤
      second k μ f x.1 + 2*(p:ℝ)^2*distance k x.1 x.2 := by
  rw [test_lift k μ f (fun t ↦ (t:ℝ)^2)]
  have hb (Y : Tr) (a : A) : |(f (x.1,Y) a:ℝ)^2| ≤ (p:ℝ)^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf _ _) _
  have he := abs_expectation_sub_le_two_mul_bound_mul_tvDist (run k x.2) (fresh x.1)
    (fun Y ↦ expectation μ fun a ↦ (f (x.1,Y) a:ℝ)^2) ((p:ℝ)^2)
    (fun Y ↦ abs_average μ (hb Y))
  exact sub_le_iff_le_add'.mp (abs_le.mp he).2

end

/-! ## A public weak parity row on independent fresh samples suffices -/

section
variable (k z : ℕ)
local notation "p" => modulus (FreeSet.index k)
local notation "I" => Fin (aux k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "Ω" => Bits (aux k) × IntervalTriangle.Table k
local notation "φ" => BinaryGate.phase k
local notation "α₀" => 2^(width (FreeSet.index k)-6*z)
local notation "L" => 2^(5*z)
local notation "Coins" => Recycle.Coins (Nat.choose (aux k) 2) (Nat.choose (aux k) 2)
local notation "Tapes" => Recycle.Coins (Nat.choose (aux k) 2) (Nat.choose (aux k) 2) ×
  (Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k)))

variable {A : Type} [Fintype A] (μ : ProbComp A) (f : Bits (aux k) × IntervalTriangle.Table k → A → ℤ)

theorem first (hr : 3 ≤ rounds k) (ha : LevelResample.Accurate k z)
    (hf : Bounded k f) (i j : I) {t : ℝ}
    (hm : ∀ s, mean k μ f s = (parity k i j s:ℝ)*t) :
    ((L:ℕ):ℝ)*LevelAmplitude.bias k i j (coins k μ) (lift k f) t ≤ ((α₀:ℕ):ℝ)^2 := by
  have h := integrate (joint k) (moved k μ f hf)
  simp only [expectation_const_mul,hm] at h
  refine le_trans (mul_le_mul_of_nonneg_left (h.trans
    (mul_le_mul_of_nonneg_left (LevelResample.average k hr) (by positivity)))
    (Nat.cast_nonneg _)) ?_
  unfold LevelResample.Accurate at ha
  linarith only [ha]

theorem energy (hr : 3 ≤ rounds k) (ha : LevelResample.Accurate k z)
    (hf : Bounded k f) (hv : ∀ s, second k μ f s ≤ 4*((α₀:ℕ):ℝ)^2) :
    LevelAmplitude.energy k (coins k μ) (lift k f) ≤ 5*((α₀:ℕ):ℝ)^2 := by
  have h := integrate (joint k) fun x ↦ (spread k μ f hf x).trans
    (add_le_add (hv x.1) le_rfl)
  rw [expectation_add,expectation_const,expectation_const_mul] at h
  refine h.trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (LevelResample.average k hr) (by positivity))).trans ?_)
  have h₀ : 1 ≤ ((L:ℕ):ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by decide : 0 < 2)
  have hp : 0 ≤ LevelResample.price k := by unfold LevelResample.price LevelResample.loss; positivity
  have h₁ := mul_le_mul_of_nonneg_right h₀ (show 0 ≤ (p:ℝ)^2 * LevelResample.price k by positivity)
  unfold LevelResample.Accurate at ha
  linarith only [ha,h₁,sq_nonneg ((α₀:ℕ):ℝ)]

def Weak (r : ℕ) :=
  ∃ (i j : I), i < j ∧ ∃ (Y : Type) (_ : Fintype Y) (ν : ProbComp Y) (V : Y → Map)
    (e : Ω → Y → ℤ) (t : ℝ),
      (∀ a, Cost k (V a) r) ∧
      (∀ (x : Ω) a, φ x.1 (V a x.2) = (e x a:R)) ∧ Bounded k e ∧
      ((α₀:ℕ):ℝ) ≤ 4*t ∧ t ≤ 2*((α₀:ℕ):ℝ) ∧
      (∀ s, mean k ν e s = (parity k i j s:ℝ)*t) ∧
      ∀ s, second k ν e s ≤ 4*((α₀:ℕ):ℝ)^2

theorem sufficient (hr : 3 ≤ rounds k) (ha : LevelResample.Accurate k z)
    (P : Polynomial ℕ) (h : Weak k z (P.eval k)) :
    LevelAmplitude.Weak k z ((LevelResample.overhead + P).eval k) := by
  obtain ⟨i,j,hi,Y,hY,ν,V,e,t,hv,he,hb,ht,ht',hm,hs⟩ := h
  refine ⟨i,j,hi,Tapes × Y,inferInstance,coins k ν,
    fun a X ↦ V a.2 (reroll k a.1 X),lift k e,t,?_,?_,ht,ht',
    first k z ν e hr ha hb i j hm,energy k z ν e hr ha hb hs⟩
  · exact fun a ↦ LevelResample.circuit k a.1 P (hv a.2)
  exact fun x a ↦ he (x.1,reroll k a.1 x.2) a.2

end

def Programs : Prop :=
  ∀ c : ℕ, ∃ P : Polynomial ℕ, ∀ᶠ i in atTop, Weak i (Query.depth c i) (P.eval i)

theorem programs (h : Programs) : LevelAmplitude.Programs := by
  intro c
  obtain ⟨P,hp⟩ := h c
  refine ⟨LevelResample.overhead + P,?_⟩
  filter_upwards [hp,LevelResample.affordable c,
    FreeSet.growing.eventually (eventually_ge_atTop 3)] with k hk ha hr
  exact sufficient k _ hr ha P hk

theorem family (hl : OuterLWE.Secure FreeSet.index aux) (h : Programs) :
    Operational.Reusable noise ∧ Full :=
  LevelAmplitude.family hl (programs h)

end FormalProof4FHE.LWE.GSWOneCircular.LevelFresh
