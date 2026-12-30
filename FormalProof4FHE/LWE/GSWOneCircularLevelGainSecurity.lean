import FormalProof4FHE.LWE.GSWOneCircularLevelGainCalibrationBounds

/-! # Small signed gain suffices for stored security -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LevelGain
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
open IntervalCover (noise)
open FreeSet (aux rounds)
open ActiveSet (Full)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate
open LevelMoment (moment)

open OnePairPhase (Cost)

open UniversalShuffle (integrate)

open LevelAverage (joint)

open LevelResample (reroll)
open LevelAmplitude (parity)

open LevelAmplitude (residual offset)
open LevelBit (signal energy)

/-! ## Charging the accumulated second moment against the signed gain -/

section
variable (k z : ℕ)
local notation "I" => Fin (aux k)
local notation "h₀" => ((2^(width (FreeSet.index k)-6*z):ℕ):ℝ)
local notation "P₀" => ((modulus (FreeSet.index k)):ℝ)
local notation "F₀" => ((2^(width (FreeSet.index k)-z-2):ℕ):ℝ)
local notation "L₀" => ((2^(5*z):ℕ):ℝ)
variable {A : Type} [Fintype A] (μ : ProbComp A) (f : Bits (aux k) × IntervalTriangle.Table k → A → ℤ)

theorem control (i j : I) (hr : 3 ≤ rounds k) (hf : LevelFresh.Bounded k f)
    {t v : ℝ} (hm : ∀ s, LevelFresh.mean k μ f s = (parity k i j s:ℝ)*t)
    (hv : ∀ s, LevelFresh.second k μ f s ≤ v) {m l : ℕ} (hl : m ≤ l) (hb : Fits k z l)
    (hc : |(m:ℝ)*t-F₀| ≤ 2*h₀) (hs : m*v ≤ L₀*h₀^2) :
    LevelAverage.bound k (LevelFresh.coins k μ) (residual k z i j)
      (LevelFresh.lift k f) m ≤ 15*L₀*h₀^2 := by
  let u := LevelAmplitude.bias k i j (LevelFresh.coins k μ) (LevelFresh.lift k f) t
  let y := LevelAmplitude.energy k (LevelFresh.coins k μ) (LevelFresh.lift k f)
  have hp : 0 ≤ LevelResample.price k := by unfold LevelResample.price LevelResample.loss; positivity
  have h₁ : u ≤ 4*P₀^2 * LevelResample.price k := by
    have h := integrate (joint k) (LevelFresh.moved k μ f hf)
    simp only [expectation_const_mul,hm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (LevelResample.average k hr) (by positivity))
  have h₂ : y ≤ v + 4*P₀^2 * LevelResample.price k := by
    have h := integrate (joint k) fun x ↦ (LevelFresh.spread k μ f hf x).trans
      (add_le_add (hv x.1) le_rfl)
    rw [expectation_add,expectation_const,expectation_const_mul] at h
    refine h.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left
      (LevelResample.average k hr) (by positivity)).trans ?_))
    gcongr
    norm_num
  have h₃ : (m:ℝ)^2*u ≤ h₀^2 := by
    refine (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans (le_trans ?_ hb)
    gcongr
  have h₄ : (m:ℝ)*y ≤ L₀*h₀^2 + h₀^2 := by
    refine (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)).trans ?_
    rw [mul_add]
    refine add_le_add hs (le_trans ?_ hb)
    exact mul_le_mul_of_nonneg_right (by
      exact_mod_cast hl.trans (Nat.le_self_pow (by decide : 2 ≠ 0) l)) (by positivity)
  have ho : 1 ≤ L₀ := by exact_mod_cast Nat.one_le_pow _ _ (by decide : 0 < 2)
  refine le_trans (b := 2*m^2*u + 8*h₀^2 + m*y) (add_le_add ?_ le_rfl) ?_
  · unfold u LevelAmplitude.bias
    rw [← expectation_const_mul,← expectation_const (joint k) (8*h₀^2),← expectation_add]
    refine integrate _ fun x ↦ LevelAmplitude.shift_sq ?_ hc ?_
    · unfold parity LevelAmplitude.sign
      split <;> norm_num
    simp only [LevelAmplitude.residual,Int.cast_neg,Int.cast_mul,Int.cast_natCast]
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_right ho (sq_nonneg h₀),sq_nonneg h₀]

end

/-! ## Turning a polynomial signed gain into a single-pair circuit -/

section
variable (k z : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "I" => Fin (aux k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "Ω" => Bits (aux k) × IntervalTriangle.Table k
local notation "φ" => BinaryGate.phase k
local notation "T" => Finset (Fin (Nat.choose (aux k) 2))
local notation "h₀" => ((2^(width (FreeSet.index k)-6*z):ℕ):ℝ)
local notation "P₀" => ((modulus (FreeSet.index k)):ℝ)
variable {A : Type} [Fintype A] (μ : ProbComp A) (f : Bits (aux k) × IntervalTriangle.Table k → A → ℤ)

theorem row (i j : I) (h : i < j) (hr : 3 ≤ rounds k)
    (hz : LevelAmplitude.Ready k z) (P Q : Polynomial ℕ) (ha : Fits k z (Q.eval k))
    (V : A → Map) (hc : ∀ a, Cost k (V a) (P.eval k))
    (hf : ∀ (x : Ω) a, φ x.1 (V a x.2) = (f x a:R)) (hb : LevelFresh.Bounded k f)
    {t v : ℝ} (hm : ∀ s, LevelFresh.mean k μ f s = (parity k i j s:ℝ)*t)
    (hv : ∀ s, LevelFresh.second k μ f s ≤ v) (ht : t^2 ≤ v)
    (he : P₀^2 ≤ ((Q.eval k:ℕ):ℝ)*(2*h₀*t-v)) :
    LevelPair.Enough k z ((LevelAverage.size (LevelResample.overhead+P) Q).eval k) := by
  obtain ⟨m,hml,hm₁,hm₂⟩ := calibrate k z hz ht he
  refine LevelAverage.enough k z i j h (LevelFresh.coins k μ) (offset k z i j)
    (fun a X ↦ V a.2 (reroll k a.1 X)) (residual k z i j) (LevelFresh.lift k f)
    (LevelAmplitude.phase_offset k z hz i j) ?_ _ _
    (fun a ↦ LevelResample.circuit k a.1 P (hc a.2)) hml ?_
  · exact fun x a ↦ hf (x.1,reroll k a.1 x.2) a.2
  exact (mul_le_mul_of_nonneg_left (control k z μ f i j hr hb hm hv hml ha hm₁ hm₂)
    (by positivity)).trans (LevelAmplitude.room k z hz)

end

section
variable (k z : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "I" => Fin (aux k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "φ" => BinaryGate.phase k
local notation "T" => Finset (Fin (Nat.choose (aux k) 2))
local notation "h₀" => ((2^(width (FreeSet.index k)-6*z):ℕ):ℝ)
local notation "P₀" => ((modulus (FreeSet.index k)):ℝ)

def Weak (r l : ℕ) :=
  ∃ (U : T) (Y : Type) (_ : Fintype Y) (ν : ProbComp Y) (V : Y → Map)
    (e : Ks → Bool → Tr → Y → ℤ),
    (∀ a, Cost k (V a) r) ∧
    (∀ s b X a, φ s (V a X) = (e s b X a:R)) ∧
    (∀ s b X a, |(e s b X a:ℝ)| ≤ P₀) ∧
    P₀^2 ≤ l * (2*h₀*signal k ν e U - energy k ν e U)

noncomputable def size (P Q : Polynomial ℕ) :=
  LevelAverage.size (LevelResample.overhead + LevelBit.work P) Q

theorem enough (hr : 3 ≤ rounds k) (hz : LevelAmplitude.Ready k z)
    (P Q : Polynomial ℕ) (ha : Fits k z (Q.eval k)) (h : Weak k z (P.eval k) (Q.eval k)) :
    LevelPair.Enough k z ((size P Q).eval k) := by
  obtain ⟨U,Y,hY,ν,V,e,hv,he,hb,ht⟩ := h
  have hd := BinaryGate.many k (by omega)
  let i : I := ⟨0,by omega⟩
  let j : I := ⟨1,hd⟩
  exact row k z (LevelBit.coins k ν) (LevelBit.lift k e i j U) i j (show 0 < (1:ℕ) by decide)
    hr hz (LevelBit.work P) Q ha (fun a ↦ LevelBit.compile k i j U a.1 (V a.2))
    (fun a ↦ LevelBit.gates k i j U a.1 P (hv a.2)) (LevelBit.lifted k e i j U V he)
    (LevelBit.bounded k e i j U hb) (LevelBit.mean k ν e i j U)
    (fun s ↦ (LevelBit.second k ν e i j U s).le) (LevelBit.signal_sq k ν e U) ht

end

def Programs : Prop :=
  ∀ c : ℕ, ∃ P Q : Polynomial ℕ, ∀ᶠ i in atTop, Weak i (Query.depth c i) (P.eval i) (Q.eval i)

theorem programs (h : Programs) : LevelPair.Programs := by
  intro c
  obtain ⟨P,Q,hp⟩ := h c
  refine ⟨size P Q,?_⟩
  filter_upwards [hp,fits c Q,LevelAmplitude.ready c,
    FreeSet.growing.eventually (eventually_ge_atTop 3)] with k hk ha hz hr
  exact enough k _ hr hz P Q ha hk

theorem family (hl : OuterLWE.Secure FreeSet.index aux) (h : Programs) :
    Operational.Reusable noise ∧ Full :=
  LevelPair.family hl (programs h)

end FormalProof4FHE.LWE.GSWOneCircular.LevelGain
