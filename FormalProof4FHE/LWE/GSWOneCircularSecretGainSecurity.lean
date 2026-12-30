import FormalProof4FHE.LWE.GSWOneCircularLevelGainSecurity

/-! # Full stored security from one averaged pair correlation on ordinary zero rows -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SecretGain
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Worst.Padding
open FreeSet (aux rounds)
open OnePairPhase (Cost)
open BoundedMoment
open ActiveSet (Full)
open IntervalCover (noise)
open UniversalShuffle (integrate)
open LevelAmplitude (parity)
open LevelBit (prepare signed)
open Parity (combine)

/-! ## Isolating the coefficient of a secret pair by independent complements -/

section

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "I" => Fin (aux k)
local notation "fresh" s:arg => Tangent.Twin.fixed
  (UniformInterval.draw (modulus (FreeSet.index k)) (WideCenter.radius k)) (Nat.choose (aux k) 2) s
local notation "Ω" => Bits (aux k) × IntervalTriangle.Table k
local notation "Fn" => Bits (aux k) → IntervalTriangle.Table k → ℤ
local notation "F" => Bits (aux k) → IntervalTriangle.Table k → ℝ

noncomputable def experiment (G : F) :=
  𝔼 s : Ks, expectation (fresh s) (G s)

def tape (i j : I) (b : Bool) (r : Ks) := (r,(r i ^^ r j) ^^ b)

def send (i j : I) (b : Bool) (r : Ks) (X : Tr) :=
  prepare k i j ∅ (tape k i j b r) X

theorem empty_input (b : Bool) (X : Tr) : BitScale.input k ∅ b X = X := by
  have he : BitScale.message k ∅ b = 0 := by funext l; simp [BitScale.message]
  simp [BitScale.input,he]

theorem law (i j : I) (b : Bool) (s : Ks) (G : F) :
    (expectation (fresh s) fun X ↦ 𝔼 r : Ks, G (combine s r) (send k i j b r X)) =
      experiment k G := by
  rw [Mini.Remix.Roll.Wet.exchange,experiment]
  refine Fintype.expect_equiv (Parity.flipBy s) _ _ fun r ↦ ?_
  have he := LevelBit.fresh_input k i j ∅ (tape k i j b r) s (G (combine s r))
  simp only [empty_input] at he
  exact he

def applySign (b : Bool) (t : ℝ) := if b then -t else t

theorem orient (i j : I) (b : Bool) (s r : Ks) (v : ℤ) :
    ((if (tape k i j b r).2 then -v else v : ℤ):ℝ) =
      (parity k i j s:ℝ)*applySign b ((parity k i j (combine s r):ℝ)*(v:ℝ)) := by
  cases hi : s i <;> cases hj : s j <;> cases hr : r i <;> cases hu : r j <;> cases b <;>
    simp [tape,applySign,parity,LevelAmplitude.sign,Parity.combine,hi,hj,hr,hu]

def lift (i j : I) (b : Bool) (f : Fn) (x : Ω) (r : Ks) : ℤ :=
  let t := f (combine x.1 r) (send k i j b r x.2)
  if (tape k i j b r).2 then -t else t

noncomputable def signal (i j : I) (f : Fn) :=
  experiment k (fun s X ↦ (parity k i j s:ℝ)*(f s X:ℝ))

noncomputable def energy (f : Fn) :=
  experiment k (fun s X ↦ (f s X:ℝ)^2)

theorem signal_sq (i j : I) (f : Fn) : (signal k i j f)^2 ≤ energy k f := by
  unfold signal energy experiment
  refine (Tangent.mean_square _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
  refine (NativeOrbit.mean_square _ _).trans (integrate _ fun X ↦ ?_)
  cases he : s i ^^ s j <;> simp [parity,LevelAmplitude.sign,he]

theorem second (i j : I) (b : Bool) (f : Fn) (s : Ks) :
    LevelFresh.second k ($ᵗ Ks) (lift k i j b f) s = energy k f := by
  have he (a : Bool) (v : ℤ) : ((if a then -v else v : ℤ):ℝ)^2 = (v:ℝ)^2 := by
    cases a <;> simp
  rw [energy,← law k i j b s]
  simp only [LevelFresh.second,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,lift,he]

theorem mean (i j : I) (b : Bool) (f : Fn) (s : Ks) :
    LevelFresh.mean k ($ᵗ Ks) (lift k i j b f) s =
      (parity k i j s:ℝ) * applySign b (signal k i j f) := by
  rw [signal,← law k i j b s]
  have he (x : ℝ) : applySign b x = applySign b 1 * x := by cases b <;> simp [applySign]
  simp only [LevelFresh.mean,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,lift,orient k i j b s]
  simp only [show ∀ x : ℝ, applySign b x = (if b then (-1:ℝ) else 1) * x from he,
    ← Finset.mul_expect,expectation_const_mul]

end

/-! ## Averaged signed gain on one pair without a marked input column -/

section

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "p" => modulus (FreeSet.index k)
local notation "I" => Fin (aux k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "mag" => LatticeCrypto.centeredRepr
local notation "φ" => BinaryGate.phase k
local notation "Amt" z:arg => ((2^(width (FreeSet.index k)-6*z):ℕ):ℝ)
local notation "p₀" => ((modulus (FreeSet.index k)):ℝ)
local notation "Ω" => Bits (aux k) × IntervalTriangle.Table k
local notation "Fn" => Bits (aux k) → IntervalTriangle.Table k → ℤ

theorem phase (i j : I) (b : Bool) (V : Map) (f : Fn)
    (hf : ∀ s X, φ s (V X) = (f s X:R)) (x : Ω) (r : Ks) :
    φ x.1 (LevelBit.compile k i j ∅ (tape k i j b r) V x.2) =
      (lift k i j b f x r:R) := by
  rw [LevelBit.compile,LevelBit.phase_signed,hf,lift]
  simp only [send,tape]
  by_cases h : ((r i ^^ r j) ^^ b) = true <;> simp [h]

theorem bounded (i j : I) (b : Bool) (f : Fn) (hf : ∀ s X, |(f s X:ℝ)| ≤ p₀) :
    LevelFresh.Bounded k (lift k i j b f) := by
  intro x r
  simp only [lift]
  split <;> simpa only [Int.cast_neg,abs_neg] using
    hf (combine x.1 r) (send k i j b r x.2)

theorem choose (x : ℝ) : ∃ b, applySign b x = |x| := by
  rcases le_total 0 x with h|h
  · exact ⟨false,(abs_of_nonneg h).symm⟩
  exact ⟨true,(abs_of_nonpos h).symm⟩

variable (z : ℕ)

def Weak (m l : ℕ) :=
  ∃ (i j : I) (V : Map) (f : Fn), i < j ∧ Cost k V m ∧
    (∀ s X, φ s (V X) = (f s X:R)) ∧ (∀ s X, |(f s X:ℝ)| ≤ p₀) ∧
    p₀^2 ≤ (l:ℝ)*(2*Amt z*|signal k i j f| - energy k f)

theorem enough (hr : 3 ≤ rounds k) (hz : LevelAmplitude.Ready k z)
    (P Q : Polynomial ℕ) (ha : LevelGain.Fits k z (Q.eval k))
    (h : Weak k z (P.eval k) (Q.eval k)) :
    LevelPair.Enough k z ((LevelGain.size P Q).eval k) := by
  obtain ⟨i,j,V,f,hij,hv,hf,hb,he⟩ := h
  obtain ⟨b,hs⟩ := choose (signal k i j f)
  exact LevelGain.row k z ($ᵗ Ks) (lift k i j b f) i j hij hr hz (LevelBit.work P) Q ha
    (fun r ↦ LevelBit.compile k i j ∅ (tape k i j b r) V)
    (fun r ↦ LevelBit.gates k i j ∅ (tape k i j b r) P hv)
    (phase k i j b V f hf) (bounded k i j b f hb)
    (fun s ↦ (mean k i j b f s).trans (congrArg ((parity k i j s:ℝ) * ·) hs))
    (fun s ↦ (second k i j b f s).le)
    (by rw [sq_abs]; exact signal_sq k i j f) he

def value (V : Map) (s : Ks) (X : Tr) := mag (φ s (V X))

theorem represents (V : Map) (s : Ks) (X : Tr) : φ s (V X) = (value k V s X:R) :=
  LatticeCrypto.centeredRepr_intCast _

theorem small (V : Map) (s : Ks) (X : Tr) : |(value k V s X:ℝ)| ≤ p₀ := by
  have hb : (value k V s X).natAbs ≤ p := by
    rw [value,LatticeCrypto.centeredRepr_eq_valMinAbs]
    exact (ZMod.natAbs_valMinAbs_le _).trans (Nat.div_le_self _ _)
  have he : |value k V s X| ≤ (p:ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hb
  exact_mod_cast he

def Better (m l : ℕ) :=
  ∃ (i j : I) (V : Map), i < j ∧ Cost k V m ∧
    p₀^2 ≤ (l:ℝ)*(2*Amt z*|signal k i j (value k V)| - energy k (value k V))

theorem sufficient {m l : ℕ} (h : Better k z m l) : Weak k z m l := by
  obtain ⟨i,j,V,hij,hv,he⟩ := h
  exact ⟨i,j,V,value k V,hij,hv,represents k V,small k V,he⟩

end

def Programs : Prop :=
  ∀ c : ℕ, ∃ P Q : Polynomial ℕ, ∀ᶠ k in atTop, Better k (Query.depth c k) (P.eval k) (Q.eval k)

theorem programs (h : Programs) : LevelPair.Programs := by
  intro c
  obtain ⟨P,Q,hp⟩ := h c
  refine ⟨LevelGain.size P Q,?_⟩
  filter_upwards [hp,LevelGain.fits c Q,LevelAmplitude.ready c,
    FreeSet.growing.eventually (eventually_ge_atTop 3)] with k hk ha hz hr
  exact enough k _ hr hz P Q ha (sufficient k _ hk)

theorem family (hl : OuterLWE.Secure FreeSet.index aux) (h : Programs) :
    Operational.Reusable noise ∧ Full :=
  LevelPair.family hl (programs h)

end FormalProof4FHE.LWE.GSWOneCircular.SecretGain
