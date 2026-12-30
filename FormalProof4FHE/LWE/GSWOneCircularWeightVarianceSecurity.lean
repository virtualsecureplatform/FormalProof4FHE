import FormalProof4FHE.LWE.GSWOneCircularSecretRegressionSecurity
import FormalProof4FHE.LWE.GSWOneCircularWeightSliceSecurity

/-! # A variance criterion for ordinary phase outputs on three Hamming layers -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WeightVariance
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open FreeSet (aux rounds)
open OnePairPhase (Cost)
open BoundedMoment
open ActiveSet (Full)
open IntervalCover (noise)
open LevelAmplitude (parity)
open SecretGain (signal energy experiment)
open SquaredBias (expectation_sub)

open Finset
open WeightSlice (statistic mean square cost contrast project result)
open SecretRegression (pair center line gain)

/-! ## Affine components and the variance within a Hamming layer -/

section

variable (k : ℕ)
local notation "d" => aux k
local notation "J" => Fin (aux k + aux k)
local notation "VRow" => BatchTranscript (ZMod (modulus (FreeSet.index k))) (aux k + aux k)
  (Nat.choose (aux k) 2) → (Fin (aux k + aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))

noncomputable def level (V : VRow) :=
  (mean k V (d-2) + 2*mean k V d + mean k V (d+2))/4

noncomputable def slope (V : VRow) :=
  (mean k V (d+2) - mean k V (d-2))/2

noncomputable def variance (V : VRow) (l : ℕ) :=
  statistic k V (fun t ↦ ((t:ℝ) - mean k V l)^2) l

noncomputable def spread (V : VRow) :=
  (variance k V (d-2) + 2*variance k V d + variance k V (d+2))/4

theorem variance_eq (V : VRow) (l : ℕ) :
    variance k V l = square k V l - (mean k V l)^2 := by
  let m := mean k V l
  have he (t : ℤ) : ((t:ℝ) - m)^2 = (t:ℝ)^2 - (2*m)*(t:ℝ) + m^2 := by ring
  by_cases hn : (WeightSlice.layer (α := J) l).Nonempty
  · change statistic k V (fun t ↦ ((t:ℝ) - m)^2) l = square k V l - m^2
    have hl : statistic k V (fun t ↦ ((t:ℝ) - m)^2) l =
        square k V l - (2*m)*mean k V l + m^2 := by
      simp only [statistic,he,expectation_add,expectation_sub,expectation_const_mul,
        expectation_const,expect_add_distrib,expect_sub_distrib,expect_const hn,← mul_expect]
      rfl
    rw [hl]
    unfold m
    ring
  have hz := not_nonempty_iff_eq_empty.mp hn
  simp [variance,square,WeightSlice.mean,statistic,hz]

theorem split (V : VRow) :
    cost k V = spread k V + (contrast k V)^2 + (level k V)^2 + (slope k V)^2/2 := by
  simp only [spread,variance_eq,level,slope,contrast,WeightSlice.cost]
  ring

end

/-! ## Effect on the pair signal and second moment of subtracting a line -/

section

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "VRow" => BatchTranscript (ZMod (modulus (FreeSet.index k))) (aux k + aux k)
  (Nat.choose (aux k) 2) → (Fin (aux k + aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "Coin" => ((Fin (aux k) ⊕ Fin (aux k)) ≃ Fin (aux k + aux k)) ×
  Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)

variable (i j : Fin (aux k)) (a b : ℤ)

def shifted (V : VRow) (u : Coin) := center k (result k V i j u) (a-b) (pair k i j b)

theorem signed_zero (hi : i < j) :
    (𝔼 s : Ks, (parity k i j s:ℝ) * (line a b (s i) (s j):ℝ)) = 0 := by
  have ht := WeightSlice.two k i j hi
    (fun x y ↦ (LevelAmplitude.sign (x ^^ y):ℝ)*(line a b x y:ℝ))
  apply ht.trans
  norm_num [line,LevelAmplitude.sign]
  ring

theorem line_second (hi : i < j) :
    (𝔼 s : Ks, (line a b (s i) (s j):ℝ)^2) = (a:ℝ)^2 + (b:ℝ)^2/2 := by
  rw [WeightSlice.two k i j hi (fun x y ↦ (line a b x y:ℝ)^2)]
  norm_num [line]
  ring

theorem retained (hi : i < j) (V : VRow) (u : Coin) :
    signal k i j (shifted k i j a b V u) = signal k i j (result k V i j u) := by
  simp only [signal,shifted,center,SecretRegression.pair_eq,experiment,Int.cast_sub,mul_sub,
    expectation_sub,expectation_const,expect_sub_distrib,signed_zero k i j a b hi,sub_zero]

theorem affine_mean (hi : i < j) (V : VRow) :
    (𝔼 u, experiment k (fun s X ↦
      (line a b (s i) (s j):ℝ) * (result k V i j u s X:ℝ))) =
      (a:ℝ) * level k V + (b:ℝ) * slope k V / 2 := by
  have ht := WeightSlice.weighted k i j hi V (fun t ↦ (t:ℝ)) (fun x y ↦ (line a b x y:ℝ))
  refine ht.trans ?_
  simp only [level,slope,WeightSlice.mean,line,Int.cast_add,Int.cast_mul,Int.cast_sub,
    Int.cast_natCast,Int.cast_one]
  norm_num
  ring

theorem shifted_second (hi : i < j) (V : VRow) :
    (𝔼 u, energy k (shifted k i j a b V u)) =
      spread k V + (contrast k V)^2 + (level k V - a)^2 + (slope k V - b)^2/2 := by
  have hx (x y : ℤ) : ((x:ℝ)-y)^2 =
      (x:ℝ)^2 - 2*((y:ℝ) * (x:ℝ)) + (y:ℝ)^2 := by ring
  have he (u : Coin) : energy k (shifted k i j a b V u) =
      energy k (result k V i j u) -
      2 * experiment k (fun s X ↦ (line a b (s i) (s j):ℝ) * (result k V i j u s X:ℝ)) +
      ((a:ℝ)^2 + (b:ℝ)^2/2) := by
    simp only [energy,experiment,shifted,center,SecretRegression.pair_eq,Int.cast_sub,hx,
      expectation_add,expectation_sub,expectation_const,expectation_const_mul,
      expect_add_distrib,expect_sub_distrib,← mul_expect,line_second k i j a b hi]
  have hn : (univ : Finset (Coin)).Nonempty := ⟨(finSumFinEquiv,0),mem_univ _⟩
  simp only [he,expect_add_distrib,expect_sub_distrib,← mul_expect,expect_const hn]
  rw [WeightSlice.energy k i j hi,affine_mean k i j a b hi,split]
  ring

end

/-! ## Bounding the cost of the two integer roundings and fixing all public choices -/

section

variable (k : ℕ)
local notation "I" => Fin (aux k)
local notation "Amt" z:arg => ((2^(width (FreeSet.index k)-6*z):ℕ):ℝ)
local notation "p₀" => ((modulus (FreeSet.index k)):ℝ)
local notation "VRow" => BatchTranscript (ZMod (modulus (FreeSet.index k))) (aux k + aux k)
  (Nat.choose (aux k) 2) → (Fin (aux k + aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "Coin" => ((Fin (aux k) ⊕ Fin (aux k)) ≃ Fin (aux k + aux k)) ×
  Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)

theorem round_loss (x : ℝ) : (x - round x)^2 ≤ 1/4 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round x) 2
  rw [sq_abs] at h
  norm_num at h
  linarith

variable (z : ℕ)

noncomputable def margin (V : VRow) :=
  2*Amt z*|contrast k V| - (spread k V + (contrast k V)^2 + 3/8)

theorem lower (i j : I) (hi : i < j) (V : VRow) :
    margin k z V ≤ 𝔼 u, gain k z i j
      (shifted k i j (round (level k V)) (round (slope k V)) V u) := by
  have hs := WeightSlice.triangle (fun u ↦ signal k i j (result k V i j u))
  rw [WeightSlice.signal k i j hi V] at hs
  simp only [margin,gain,expect_sub_distrib,← mul_expect,retained k i j _ _ hi]
  rw [shifted_second k i j _ _ hi]
  refine sub_le_sub (mul_le_mul_of_nonneg_left hs (by positivity)) ?_
  linarith only [round_loss (level k V),round_loss (slope k V)]

def Better (m l : ℕ) : Prop :=
  ∃ V : VRow, ComplementTable.Size k V m ∧ p₀^2 ≤ (l:ℝ) * margin k z V

theorem sufficient (hr : 1 ≤ rounds k) (P : Polynomial ℕ) {l : ℕ}
    (h : Better k z (P.eval k) l) :
    SecretRegression.Better k z ((BinaryGate.work (ComplementTable.work P)).eval k) l := by
  obtain ⟨V,hv,he⟩ := h
  have hd := BinaryGate.many k hr
  let i : I := ⟨0,by omega⟩
  let j : I := ⟨1,hd⟩
  have hij : i < j := show 0 < (1:ℕ) by decide
  have ht := he.trans (mul_le_mul_of_nonneg_left (lower k z i j hij V) (Nat.cast_nonneg _))
  rw [mul_expect] at ht
  have hn : (univ : Finset (Coin)).Nonempty := ⟨(finSumFinEquiv,0),mem_univ _⟩
  obtain ⟨u,_,hu⟩ := exists_le_of_le_expect hn ht
  let a := round (level k V)
  let b := round (slope k V)
  have hp : Cost k (project k V i j u) ((ComplementTable.work P).eval k) :=
    ComplementTable.build k _ _ _ P hv
  refine ⟨i,j,_,shifted k i j a b V u,hij,SecretRegression.build k (a-b)
    (pair k i j b) (ComplementTable.work P) hp,?_,hu⟩
  exact SecretRegression.corrected k _ _ (SecretGain.represents k _) _ _

end

def Programs : Prop :=
  ∀ c : ℕ, ∃ P Q : Polynomial ℕ, ∀ᶠ k in atTop, Better k (Query.depth c k) (P.eval k) (Q.eval k)

theorem programs (h : Programs) : SecretRegression.Programs := by
  intro c
  obtain ⟨P,Q,hp⟩ := h c
  refine ⟨BinaryGate.work (ComplementTable.work P),Q,?_⟩
  filter_upwards [hp,FreeSet.growing.eventually (eventually_ge_atTop 1)] with k hk hr
  exact sufficient k _ hr P hk

theorem family (hl : OuterLWE.Secure FreeSet.index aux) (h : Programs) :
    Operational.Reusable noise ∧ Full :=
  SecretRegression.family hl (programs h)

end FormalProof4FHE.LWE.GSWOneCircular.WeightVariance
