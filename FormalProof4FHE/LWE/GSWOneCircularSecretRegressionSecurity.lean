import FormalProof4FHE.LWE.GSWOneCircularSecretGainSecurity
import FormalProof4FHE.LWE.GSWOneCircularLevelRegressionSecurity

/-! # Optimizing integer phase lifts in the secret pair comparison -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SecretRegression
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)
open OnePairPhase (Cost)
open BoundedMoment
open ActiveSet (Full)
open IntervalCover (noise)
open UniversalShuffle (integrate)
open LevelAmplitude (parity)
open LevelBit (signed)
open SecretGain (signal energy experiment)
open SquaredBias (expectation_sub)
open LevelRegression (nearest)

/-! ## Removing a fixed integral affine offset with one word addition -/

section

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "I" => Fin (aux k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "φ" => BinaryGate.phase k
local notation "Fn" => Bits (aux k) → IntervalTriangle.Table k → ℤ

def affine (a : ℤ) (u : I → ℤ) (s : Ks) : ℤ := a + ∑ i, (s i).toNat * u i

def adjust (V : Map) (a : ℤ) (u : I → ℤ) : Map :=
  fun X ↦ V X + (fun i ↦ (u i:R),-(a:R))

def center (f : Fn) (a : ℤ) (u : I → ℤ) : Fn :=
  fun s X ↦ f s X - affine k a u s

theorem embedding (s : Ks) (u : I → ℤ) :
    binaryEmbed s ⬝ᵥ (fun i ↦ (u i:R)) = ((∑ i, ((s i).toNat:ℤ) * u i : ℤ):R) := by
  rw [dotProduct,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases h : s i <;> simp [binaryEmbed,h]

theorem corrected (V : Map) (f : Fn) (hf : ∀ s X, φ s (V X) = (f s X:R))
    (a : ℤ) (u : I → ℤ) (s : Ks) (X : Tr) :
    φ s (adjust k V a u X) = (center k f a u s X:R) := by
  rw [center,affine,Int.cast_sub,Int.cast_add,← hf,← embedding]
  simp only [adjust,BinaryGate.phase,Prod.snd_add,Prod.fst_add,dotProduct_add]
  abel

theorem build (a : ℤ) (u : I → ℤ) {V : Map} (P : Polynomial ℕ) (hv : Cost k V (P.eval k)) :
    Cost k (adjust k V a u) ((BinaryGate.work P).eval k) := by
  have hp : p = 2^w := by unfold modulus; rfl
  have ht : P.eval k+0+adder w ≤ (BinaryGate.work P).eval k := by
    have := BinaryGate.budget k P
    omega
  exact ⟨fun i ↦ (plus hp (hv.1 i) (constant (u i:R))).budget ht,
    (plus hp hv.2 (constant (-(a:R)))).budget ht⟩

def pair (i j : I) (b : ℤ) : I → ℤ := Pi.single i b + Pi.single j b

def line (a b : ℤ) (x y : Bool) := a + b * ((x.toNat:ℤ) + y.toNat - 1)

theorem pair_eq (i j : I) (a b : ℤ) (s : Ks) :
    affine k (a-b) (pair k i j b) s = line a b (s i) (s j) := by
  have ht : affine k (a-b) (pair k i j b) s =
      (a-b) + (fun l ↦ ((s l).toNat:ℤ)) ⬝ᵥ pair k i j b := rfl
  rw [ht,pair,dotProduct_add,dotProduct_single,dotProduct_single,line]
  ring

end

/-! ## Replacing arbitrary phase lifts by the nearest signed lift -/

section

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "I" => Fin (aux k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "φ" => BinaryGate.phase k
local notation "Amt" z:arg => ((2^(width (FreeSet.index k)-6*z):ℕ):ℝ)
local notation "p₀" => ((modulus (FreeSet.index k)):ℝ)
local notation "Fn" => Bits (aux k) → IntervalTriangle.Table k → ℤ

variable (z : ℕ)

def direction (b : Bool) (i j : I) (s : Ks) := (s i ^^ s j) ^^ b

noncomputable def gain (i j : I) (f : Fn) := 2 * Amt z * |signal k i j f| - energy k f

noncomputable def signedGain (b : Bool) (i j : I) (f : Fn) :=
  2 * Amt z * SecretGain.applySign b (signal k i j f) - energy k f

noncomputable def payoff (b : Bool) (i j : I) (s : Ks) (t : ℤ) :=
  2 * Amt z * ((LevelAmplitude.sign (direction k b i j s):ℝ) * t) - (t:ℝ)^2

theorem exact_payoff (b : Bool) (i j : I) (f : Fn) :
    experiment k (fun s X ↦ payoff k z b i j s (f s X)) = signedGain k z b i j f := by
  let a : ℝ := if b then -1 else 1
  have he (s : Ks) (t : ℤ) : (LevelAmplitude.sign (direction k b i j s):ℝ) * t =
      a * ((parity k i j s:ℝ) * t) := by
    cases b <;> cases h : s i ^^ s j <;>
      simp [LevelAmplitude.sign,parity,direction,h,a]
  have hs (x : ℝ) : SecretGain.applySign b x = a*x := by
    cases b <;> simp [a,SecretGain.applySign]
  simp only [signedGain,hs,payoff,he,signal,energy,experiment,expectation_sub,
    expectation_const_mul,Finset.expect_sub_distrib,← Finset.mul_expect]

theorem optimal (b : Bool) (i j : I) (s : Ks) (Y : Row) (t : ℤ) (ht : φ s Y = (t:R)) :
    payoff k z b i j s t ≤
      payoff k z b i j s (nearest k z s (direction k b i j s) Y) := by
  let x := direction k b i j s
  let a := nearest k z s x Y
  have he : ((a:ℝ) - (LevelRegression.target k z x:ℝ))^2 = (LevelRegression.residual k z s x Y:ℝ)^2 := by
    simp [a,nearest]
  have hm := he.trans_le (LevelRegression.optimal k z s x Y t ht)
  rw [LevelRegression.square,LevelRegression.square] at hm
  exact (sub_le_sub_iff_left _).mp hm

theorem improves (i j : I) (V : Map) (f : Fn) (hf : ∀ s X, φ s (V X) = (f s X:R)) :
    ∃ b, gain k z i j f ≤ gain k z i j
      (fun s X ↦ nearest k z s (direction k b i j s) (V X)) := by
  obtain ⟨b,hb⟩ := SecretGain.choose (signal k i j f)
  refine ⟨b,?_⟩
  let g := fun s X ↦ nearest k z s (direction k b i j s) (V X)
  have he : gain k z i j f = signedGain k z b i j f := by rw [gain,signedGain,hb]
  have ht : signedGain k z b i j g ≤ gain k z i j g := by
    unfold gain signedGain
    refine sub_le_sub ?_ le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    cases b
    · exact le_abs_self _
    exact neg_le_abs _
  apply le_trans _ ht
  rw [he,← exact_payoff,← exact_payoff]
  exact Finset.expect_le_expect fun s _ ↦ integrate _ fun X ↦
    optimal k z b i j s (V X) (f s X) (hf s X)

def Better (m l : ℕ) :=
  ∃ (i j : I) (V : Map) (f : Fn), i < j ∧ Cost k V m ∧ (∀ s X, φ s (V X) = (f s X:R)) ∧
    p₀^2 ≤ (l:ℝ) * gain k z i j f

theorem sufficient {m l : ℕ} (hd : 0 < z) (h : Better k z m l) : SecretGain.Weak k z m l := by
  obtain ⟨i,j,V,f,hij,hv,hf,he⟩ := h
  obtain ⟨b,hb⟩ := improves k z i j V f hf
  exact ⟨i,j,V,_,hij,hv,fun s X ↦ LevelRegression.phase_nearest k z s _ (V X),
    fun s X ↦ LevelRegression.bound k z hd s _ (V X),
    he.trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))⟩

end

def Programs : Prop :=
  ∀ c : ℕ, ∃ P Q : Polynomial ℕ, ∀ᶠ k in atTop, Better k (Query.depth c k) (P.eval k) (Q.eval k)

theorem programs (h : Programs) : LevelPair.Programs := by
  intro c
  obtain ⟨P,Q,hp⟩ := h c
  refine ⟨LevelGain.size P Q,?_⟩
  filter_upwards [hp,LevelGain.fits c Q,LevelAmplitude.ready c,
    FreeSet.growing.eventually (eventually_ge_atTop 3)] with k hk ha hn hr
  have hd : 0 < Query.depth c k := by
    by_contra! he
    have ht := Query.depth_lower c k
    rw [Nat.eq_zero_of_le_zero he,pow_zero] at ht
    omega
  exact SecretGain.enough k _ hr hn P Q ha (sufficient k _ hd hk)

theorem family (hl : OuterLWE.Secure FreeSet.index aux) (h : Programs) :
    Operational.Reusable noise ∧ Full :=
  LevelPair.family hl (programs h)

end FormalProof4FHE.LWE.GSWOneCircular.SecretRegression
