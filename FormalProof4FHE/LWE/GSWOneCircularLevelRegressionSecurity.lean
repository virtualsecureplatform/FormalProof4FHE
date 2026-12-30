import FormalProof4FHE.LWE.GSWOneCircularLevelGainSecurity

/-! # Fresh stored security from one mean-square estimate on a random encrypted bit -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LevelRegression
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
open FreeSet (aux)
open ActiveSet (Full)
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate
open PhaseBatch (law)

open OnePairPhase (Cost)

open Mini.Remix.Roll.Wet (swap)
open UniversalShuffle (integrate)
open SquaredBias (expectation_sub)

open LevelAverage (bound)

open LevelAmplitude (residual)
open LevelBit (signal energy)

open LevelBit (experiment)

/-! ## The closest integer representative to the signed target -/

section
variable (k z : ℕ)
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "q" => modulus k
local notation "Ks" => Bits (aux k)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "φ" => BinaryGate.phase k
local notation "α₀" => 2^(width (FreeSet.index k)-6*z)
local notation "h₀" => ((2^(width (FreeSet.index k)-6*z):ℕ):ℝ)
local notation "P₀" => ((modulus (FreeSet.index k)):ℝ)
local notation "H" => ((2^(width (FreeSet.index k)-6*z):ℕ):ℤ)

def target (b : Bool) : ℤ := LevelAmplitude.sign b * H

def residual (s : Ks) (b : Bool) (Y : Row) : ℤ :=
  mag (φ s Y - (target k z b:R))

def nearest (s : Ks) (b : Bool) (Y : Row) : ℤ :=
  target k z b + residual k z s b Y

theorem phase_nearest (s : Ks) (b : Bool) (Y : Row) :
    φ s Y = (nearest k z s b Y:R) := by
  rw [nearest,Int.cast_add,residual,LatticeCrypto.centeredRepr_eq_valMinAbs,ZMod.coe_valMinAbs]
  abel

theorem bound (hz : 0 < z) (s : Ks) (b : Bool) (Y : Row) :
    |(nearest k z s b Y:ℝ)| ≤ P₀ := by
  have hw : 0 < w := by unfold width scale; positivity
  have hg : 2*(α₀:ℕ) ≤ p := by
    rw [show p = 2^w by unfold modulus; rfl,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have ht : (target k z b).natAbs = α₀ := by
    cases b <;> simp [target,LevelAmplitude.sign]
  have hr : (residual k z s b Y).natAbs ≤ p/2 := by
    rw [residual,LatticeCrypto.centeredRepr_eq_valMinAbs]
    exact ZMod.natAbs_valMinAbs_le _
  have h : (nearest k z s b Y).natAbs ≤ p :=
    (Int.natAbs_add_le _ _).trans (by omega)
  have he : |nearest k z s b Y| ≤ (p:ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast h
  exact_mod_cast he

theorem optimal (s : Ks) (b : Bool) (Y : Row) (t : ℤ) (ht : φ s Y = (t:R)) :
    (residual k z s b Y:ℝ)^2 ≤ ((t:ℝ) - (target k z b:ℝ))^2 := by
  have he : |residual k z s b Y| ≤ |t - target k z b| := by
    rw [← Int.natCast_natAbs,← Int.natCast_natAbs,residual,ht,← Int.cast_sub]
    exact_mod_cast centeredRepr_intCast_natAbs_le («q» := p) (t - target k z b)
  rw [← sq_abs,← sq_abs ((t:ℝ)-_)]
  exact pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast he) _

theorem square (b : Bool) (t : ℤ) :
    ((t:ℝ) - (target k z b:ℝ))^2 =
      h₀^2 - (2*h₀*((LevelAmplitude.sign b:ℝ)*(t:ℝ)) - (t:ℝ)^2) := by
  cases b <;> simp [target,LevelAmplitude.sign] <;> ring

end

/-! ## An exact deterministic mean-square criterion -/

section
variable (k z : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "φ" => BinaryGate.phase k
local notation "fresh" s:arg => Tangent.Twin.fixed
  (UniformInterval.draw (modulus (FreeSet.index k)) (WideCenter.radius k)) (Nat.choose (aux k) 2) s
local notation "T" => Finset (Fin (Nat.choose (aux k) 2))
local notation "h₀" => ((2^(width (FreeSet.index k)-6*z):ℕ):ℝ)
local notation "Case" => Bits (aux k) × Bool × IntervalTriangle.Table k

def sample (U : T) : ProbComp Case := do
  let s ← $ᵗ Ks
  let b ← $ᵗ Bool
  let X ← fresh s
  return (s,b,BitScale.input k U b X)

theorem law (U : T) (G : Ks → Bool → Tr → ℝ) :
    experiment k U G = expectation (sample k U) (fun x ↦ G x.1 x.2.1 x.2.2) := by
  simp only [LevelBit.experiment,sample,SeedTransform.bind,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]

noncomputable def mse (U : T) (V : Map) :=
  expectation (sample k U) fun x ↦ (residual k z x.1 x.2.1 (V x.2.2):ℝ)^2

variable {A : Type} [Fintype A] (μ : ProbComp A)
  (f : Bits (aux k) → Bool → IntervalTriangle.Table k → A → ℤ)

noncomputable def loss (U : T) :=
  expectation (sample k U) fun x ↦ expectation μ fun a ↦
    ((f x.1 x.2.1 x.2.2 a:ℝ) - (target k z x.2.1:ℝ))^2

theorem identity (U : T) :
    loss k z μ f U = h₀^2 - (2*h₀*signal k μ f U - energy k μ f U) := by
  simp only [loss,square,expectation_sub,expectation_const_mul,expectation_const,
    LevelBit.signal,LevelBit.energy,law]

theorem fixed (U : T) (V : A → Map) (hf : ∀ s b X a, φ s (V a X) = (f s b X a:R)) :
    ∃ a, mse k z U (V a) ≤ loss k z μ f U := by
  obtain ⟨a,ha⟩ := LevelAverage.below μ (fun a ↦ mse k z U (V a))
  refine ⟨a,ha.trans ?_⟩
  unfold mse
  rw [swap]
  exact integrate _ fun x ↦ integrate _ fun b ↦ optimal k z x.1 x.2.1 (V b x.2.2) _
    (hf x.1 x.2.1 x.2.2 b)

theorem tight (U : T) (V : Map) :
    mse k z U V =
      loss k z (pure ()) (fun s b X _ ↦ nearest k z s b (V X)) U := by
  simp only [mse,loss,expectation_pure,nearest,Int.cast_add,add_sub_cancel_left]

end

/-! ## An inverse-polynomial improvement over a zero output -/

section
variable (k z : ℕ)
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "Ks" => Bits (aux k)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "φ" => BinaryGate.phase k
local notation "α₀" => 2^(width (FreeSet.index k)-6*z)
local notation "T" => Finset (Fin (Nat.choose (aux k) 2))
local notation "h₀" => ((2^(width (FreeSet.index k)-6*z):ℕ):ℝ)
local notation "P₀" => ((modulus (FreeSet.index k)):ℝ)

theorem zero (hz : 0 < z) (hr : LevelAmplitude.Ready k z) (U : T) :
    mse k z U (fun _ ↦ 0) = h₀^2 := by
  have ht : 2*(α₀:ℕ) < p := by
    have := hr.1
    rw [show p = 2^w by unfold modulus; rfl,← pow_succ']
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have he (s : Ks) (b : Bool) : (residual k z s b 0 : ℝ)^2 = h₀^2 := by
    have hu : (-target k z b).natAbs ≤ α₀ := by
      cases b <;> simp [target,LevelAmplitude.sign]
    rw [residual,show φ s 0 = 0 by simp [BinaryGate.phase],zero_sub,← Int.cast_neg,
      LatticeCrypto.centeredRepr_intCast_eq_of_natAbs_le _ hu ht]
    cases b <;> simp [target,LevelAmplitude.sign]
  simp only [mse,he,expectation_const]

def Better (r l : ℕ) : Prop :=
  ∃ (U : T) (V : Map), Cost k V r ∧ P₀^2 ≤ l*(h₀^2 - mse k z U V)

theorem iff_gain (hz : 0 < z) (r l : ℕ) : Better k z r l ↔ LevelGain.Weak k z r l := by
  constructor
  · rintro ⟨U,V,hv,he⟩
    refine ⟨U,Unit,inferInstance,pure (),fun _ ↦ V,fun s b X _ ↦ nearest k z s b (V X),
      fun _ ↦ hv,fun s b X _ ↦ phase_nearest k z s b (V X),
      fun s b X _ ↦ bound k z hz s b (V X),?_⟩
    rw [tight,identity,sub_sub_cancel] at he
    exact he
  rintro ⟨U,Y,hY,ν,V,e,hv,he,_,ht⟩
  obtain ⟨a,ha⟩ := fixed k z ν e U V he
  refine ⟨U,V a,hv a,ht.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
  rw [identity] at ha
  linarith only [ha]

end

def Programs : Prop :=
  ∀ c : ℕ, ∃ P Q : Polynomial ℕ, ∀ᶠ i in atTop, Better i (Query.depth c i) (P.eval i) (Q.eval i)

theorem equivalent : Programs ↔ LevelGain.Programs := by
  unfold Programs LevelGain.Programs
  have he (c i r l : ℕ) := iff_gain i (Query.depth c i) (Nat.succ_pos _) r l
  simp_rw [he]

theorem family (hl : OuterLWE.Secure FreeSet.index aux) (h : Programs) :
    Operational.Reusable noise ∧ Full :=
  LevelGain.family hl (equivalent.mp h)

end FormalProof4FHE.LWE.GSWOneCircular.LevelRegression
