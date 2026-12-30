import FormalProof4FHE.LWE.GSWOneCircularLevelUniformDifference

/-! # A weak phase response on a uniform row with ordinary helpers -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LevelUniform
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
open NativeTriangle (test)
open IntervalCover (noise)
open FreeSet (aux)
open ActiveSet (Full)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate
open PhaseBatch (phase)

open OnePairPhase (Cost)

open SquaredBias (expectation_sub)

open LevelResample (average)

/-! ## Uniform overwriting and independent response offsets -/

section
variable (k z m : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "fresh" s:arg => Tangent.Twin.fixed
  (UniformInterval.draw (modulus (FreeSet.index k)) (WideCenter.radius k)) (Nat.choose (aux k) 2) s
local notation "h₀" => ((2^(width (FreeSet.index k)-6*z):ℕ):ℝ)
local notation "Wave" => ZMod (modulus (FreeSet.index k)) → ℝ

noncomputable def term (v f : ℝ) := h₀/2 * (v*f) - f^2

noncomputable def baseline (V : Map) (c : Col) (u : Wave) (s : Ks) (X : Tr) :=
  𝔼 a, 𝔼 b, term k z (u a) (changeVal k V c s X a b)

noncomputable def freshGain (V : Map) (c : Col) (u : Wave) (s : Ks) (X : Tr) :=
  𝔼 a, 𝔼 b, term k z (u (phase k s (response k c a X) c))
    (value k V s (response k c a X) (response k c b X):ℝ)

noncomputable def uniformGain (V : Map) (c : Col) (u : Wave) :=
  𝔼 s : Ks, expectation (fresh s) (freshGain k z V c u s)

theorem translate_phase (c : Col) (s : Ks) (X : Tr) (a : R) :
    phase k s (translate k c a X) c = phase k s X c + a := by
  simp only [PhaseBatch.phase,translate,LevelSpread.add,line,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
    Pi.add_apply,Pi.sub_apply,Pi.single_eq_same]
  abel

theorem reindex (V : Map) (c : Col) (u : Wave) (s : Ks) (X : Tr) :
    freshGain k z V c u s X =
      baseline k z V c (fun a ↦ u (phase k s X c + a)) s X := by
  symm
  refine Fintype.expect_equiv (Equiv.addLeft (X.2 c)) _ _ fun a ↦ ?_
  refine Fintype.expect_equiv (Equiv.addLeft (X.2 c)) _ _ fun b ↦ ?_
  simp only [changeVal,← translate_phase k c s X a,translate_eq,Equiv.coe_addLeft]

theorem average (V : Map) (c : Col) (u : Wave) :
    (𝔼 s : Ks, expectation (fresh s) (baseline k z V c u s)) = contrast k z V c u := by
  unfold baseline
  simp only [Mini.Remix.Roll.Wet.exchange]
  rw [Finset.expect_comm,contrast]
  refine Finset.expect_congr rfl fun a _ ↦ ?_
  rw [Finset.expect_comm]
  simp only [first,second,term,expectation_sub,expectation_const_mul,
    Finset.expect_sub_distrib,← Finset.mul_expect]

end

/-! ## Charging displacement of the test function by the original error -/

section
variable (k z m : ℕ)
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "mag" => LatticeCrypto.centeredRepr
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "α₀" => 2^(width (FreeSet.index k)-6*z)
local notation "fresh" s:arg => Tangent.Twin.fixed
  (UniformInterval.draw (modulus (FreeSet.index k)) (WideCenter.radius k)) (Nat.choose (aux k) 2) s
local notation "h₀" => ((2^(width (FreeSet.index k)-6*z):ℕ):ℝ)
local notation "P₀" => ((modulus (FreeSet.index k)):ℝ)
local notation "λ₀" => WideCenter.radius k
local notation "Wave" => ZMod (modulus (FreeSet.index k)) → ℝ
local notation "small" => (1/2:ℝ)^(WideCenter.depth k)

def Smooth (u : Wave) :=
  ∀ e : R, (mag e).natAbs ≤ λ₀ → (𝔼 a, |u (e+a) - u a|) ≤ small

theorem price {x y v : ℝ} (hv : |v| ≤ P₀) :
    term k z x v ≤ term k z y v + P₀^2 * |x-y| := by
  have hp : 0 ≤ P₀ := by positivity
  have hw : h₀/2 ≤ P₀ := by
    refine le_trans (half_le_self (by positivity)) ?_
    exact_mod_cast (show (α₀:ℕ) ≤ p by
      rw [show p = 2^w by unfold modulus; rfl]
      exact Nat.pow_le_pow_right (by decide) (by omega))
  have ha : (h₀/2 * ((x-y)*v)) ≤ P₀^2 * |x-y| := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ h₀/2),sq,mul_assoc P₀,
      mul_comm P₀ |x-y|]
    exact mul_le_mul hw (mul_le_mul_of_nonneg_left hv (abs_nonneg _)) (by positivity) hp
  unfold term
  linarith only [ha]

theorem point (V : Map) (c : Col) (u : Wave) (hu : Smooth k u) (s : Ks) (X : Tr)
    (hx : (mag (phase k s X c)).natAbs ≤ λ₀) :
    freshGain k z V c u s X ≤ baseline k z V c u s X + P₀^2 * small := by
  rw [reindex]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hu _ hx) (sq_nonneg P₀)))
  rw [Finset.mul_expect,baseline,baseline,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun a _ ↦ ?_
  rw [← Finset.expect_const (Finset.univ_nonempty (α := R))
    (P₀^2 * |u (phase k s X c + a) - u a|),← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun b _ ↦ price k z
    (bounded k V s (translate k c a X) (translate k c b X))

theorem supported (c : Col) (s : Ks) (X : Tr) (hx : X ∈ support (fresh s)) :
    (mag (phase k s X c)).natAbs ≤ λ₀ := by
  simp only [Tangent.Twin.fixed,support_bind,Set.mem_iUnion,support_pure,Set.mem_singleton_iff]
    at hx
  obtain ⟨A,_,f,hf,rfl⟩ := hx
  simpa only [PhaseBatch.phase,add_sub_cancel_left] using LevelCopies.supported k f hf c

theorem compare (V : Map) (c : Col) (u : Wave) (hu : Smooth k u) :
    uniformGain k z V c u ≤ contrast k z V c u + P₀^2 * small := by
  rw [uniformGain,← average,← Finset.expect_const (Finset.univ_nonempty (α := Ks))
    (P₀^2 * small),← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [← expectation_const (fresh s) (P₀^2 * small),← expectation_add]
  exact Mini.Remix.Roll.Wet.supported _ fun X hx ↦ point k z V c u hu s X (supported k c s X hx)

end

/-! ## Full security from variation under a uniform response -/

section
variable (k z m : ℕ)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "P₀" => ((modulus (FreeSet.index k)):ℝ)
local notation "Wave" => ZMod (modulus (FreeSet.index k)) → ℝ
local notation "small" => (1/2:ℝ)^(WideCenter.depth k)

def Better (r l : ℕ) : Prop :=
  ∃ (c : Col) (V : Map) (u : Wave), Cost k V r ∧ Centered u ∧ Smooth k u ∧
    P₀^2 ≤ l * uniformGain k z V c u

theorem transfer (P Q : Polynomial ℕ) (hq : 2*((Q.eval k:ℕ):ℝ)*small ≤ 1)
    (h : Better k z (P.eval k) (Q.eval k)) :
    LevelGate.Weak k z ((work P).eval k) ((2*Q).eval k) := by
  obtain ⟨c,V,u,hv,hu,hs,hg⟩ := h
  refine enough k z V c u hu P hv ?_
  simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Nat.cast_mul,Nat.cast_ofNat]
  have hb := mul_le_mul_of_nonneg_left (compare k z V c u hs) (Nat.cast_nonneg (Q.eval k) :
    (0:ℝ) ≤ Q.eval k)
  linarith only [hg,hb,mul_le_mul_of_nonneg_right hq (sq_nonneg P₀)]

end

theorem affordable (Q : Polynomial ℕ) :
    ∀ᶠ i in atTop, 2*((Q.eval i:ℕ):ℝ)*(1/2:ℝ)^(WideCenter.depth i) ≤ 1 := by
  filter_upwards [IntervalDepth.uniform_rate (scaled (2*Q) WideCenter.decay) 0] with i hi
  rw [pow_zero,one_mul] at hi
  simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Nat.cast_mul,Nat.cast_ofNat] at hi
  exact ((le_max_left _ _).trans hi).trans (by rw [div_le_iff₀ (by positivity)]; simp)

def Programs : Prop :=
  ∀ c : ℕ, ∃ P Q : Polynomial ℕ, ∀ᶠ i in atTop, Better i (Query.depth c i) (P.eval i) (Q.eval i)

theorem programs (h : Programs) : LevelGate.Programs := by
  intro c
  obtain ⟨P,Q,hp⟩ := h c
  refine ⟨work P,2*Q,?_⟩
  filter_upwards [hp,affordable Q] with k hk ha
  exact transfer k _ P Q ha hk

theorem family (hl : OuterLWE.Secure FreeSet.index aux) (h : Programs) :
    Operational.Reusable noise ∧ Full :=
  LevelGate.family hl (programs h)

end FormalProof4FHE.LWE.GSWOneCircular.LevelUniform
