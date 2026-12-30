import FormalProof4FHE.LWE.GSWOneCircularLevelPrefixProfile

/-! # Full stored security from a mean change across phase prefixes -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LevelPrefix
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
open TriangleCenter (center)
open ActiveSet (Full)
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate
open LevelMoment (moment)

open OnePairPhase (Cost)

open LevelUniform (uniformGain)

section
variable (k z m : ℕ)
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "h₀" => ((2^(width (FreeSet.index k)-6*z):ℕ):ℝ)
local notation "P₀" => ((modulus (FreeSet.index k)):ℝ)
local notation "λ₀" => WideCenter.radius k

variable {H B' : ℕ} [NeZero H] [NeZero B'] (hp : modulus (FreeSet.index k) = H*B')

noncomputable def test (c : Col) (V : Map) :=
  (h₀/4) * (𝔼 i, 𝔼 j, |profile k hp c V j - profile k hp c V i|) - moment k c V

omit [NeZero H] [NeZero B'] in
theorem match_gain (c : Col) (V : Map) :
    uniformGain k z V c (weight hp (rank (profile k hp c V))) =
      test k z hp c V := by
  rw [test,partition,← gini]
  ring

theorem transfer (hb : 2*λ₀^2 ≤ B') (c : Col) (V : Map)
    {r l : ℕ} (hv : Cost k V r) (ht : P₀^2 ≤ l * test k z hp c V) :
    LevelUniform.Better k z r l := by
  have hu := balance (profile k hp c V)
  refine ⟨c,V,weight hp _,hv,center hp hu,smooth k hp hb hu,?_⟩
  rwa [match_gain]

end

section
variable (k z m : ℕ)
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "h₀" => ((2^(width (FreeSet.index k)-6*z):ℕ):ℝ)
local notation "P₀" => ((modulus (FreeSet.index k)):ℝ)
local notation "λ₀" => WideCenter.radius k

theorem split {t : ℕ} (ht : t ≤ w) :
    p = 2^(w-t) * 2^t := by
  rw [← pow_add,Nat.sub_add_cancel ht]
  unfold modulus
  rfl

theorem large {t : ℕ} (ht : 2*WideCenter.depth k + 1 ≤ t) :
    2*λ₀^2 ≤ 2^t := by
  unfold WideCenter.radius
  rw [← pow_mul,← pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  unfold WideCenter.depth at ht
  omega

def Better (r l : ℕ) : Prop :=
  ∃ (t : ℕ) (ht : t ≤ w), 2*WideCenter.depth k + 1 ≤ t ∧
    ∃ (c : Col) (V : Map), Cost k V r ∧
      P₀^2 ≤ l * test k z (split k ht) c V

theorem enough {r l : ℕ} (h : Better k z r l) : LevelUniform.Better k z r l := by
  obtain ⟨t,ht,hb,c,V,hv,he⟩ := h
  exact transfer k z (split k ht) (large k hb) c V hv he

theorem halves (hw : 2 ≤ w) : p = 2*2^(w-1) := by
  rw [← pow_succ',show w-1+1 = w by omega]
  unfold modulus
  rfl

theorem bit (hw : 2 ≤ w) (c : Col) (V : Map) :
    test k z (halves k hw) c V =
      (h₀/8) * |profile k (halves k hw) c V 1 - profile k (halves k hw) c V 0| -
        moment k c V := by
  unfold test
  simp only [Fintype.expect_eq_sum_div_card,Fin.sum_univ_two,Fintype.card_fin,Nat.cast_ofNat,
    sub_self,abs_zero,zero_add,add_zero]
  rw [abs_sub_comm (profile k _ c V 0)]
  ring

theorem bit_enough (hw : 2 ≤ w) (c : Col) (V : Map) {r l : ℕ} (hv : Cost k V r)
    (h : P₀^2 ≤ l * ((h₀/8) *
      |profile k (halves k hw) c V 1 - profile k (halves k hw) c V 0| - moment k c V)) :
    LevelUniform.Better k z r l := by
  rw [← bit k z hw] at h
  apply transfer k z (halves k hw) _ c V hv h
  apply large
  unfold WideCenter.depth
  omega

end

def Programs : Prop :=
  ∀ c : ℕ, ∃ P Q : Polynomial ℕ, ∀ᶠ i in atTop, Better i (Query.depth c i) (P.eval i) (Q.eval i)

theorem programs (h : Programs) : LevelUniform.Programs := by
  intro c
  obtain ⟨P,Q,hp⟩ := h c
  refine ⟨P,Q,?_⟩
  filter_upwards [hp] with k hk
  exact enough k _ hk

theorem family (hl : OuterLWE.Secure FreeSet.index aux) (h : Programs) :
    Operational.Reusable noise ∧ Full :=
  LevelUniform.family hl (programs h)

end FormalProof4FHE.LWE.GSWOneCircular.LevelPrefix
