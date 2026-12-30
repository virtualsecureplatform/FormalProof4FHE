import FormalProof4FHE.LWE.GSWOneCircularQueryRouteCircuit

/-! # Full stored security from predicting the phase of one fixed aggregate -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.QueryFixed
open OracleComp Matrix Filter Finset
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Worst.Padding
open TFHE.NoiseBounds
open FreeSet (aux rounds)
open OnePairPhase (Cost rekey)
open PublicRefresh (put)
open BoundedMoment
open ActiveSet (Full)
open IntervalCover (noise)
open QueryOrbit (Balanced standard)
open QueryKernel (payment)
open QuerySingle (score mean)
open QueryRoute (restore reorder)

/-! ## One fixed mask and the joint law of a secret and its ordinary helpers -/

section

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "p" => modulus (FreeSet.index k)
local notation "I" => Fin (aux k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "mag" => LatticeCrypto.centeredRepr
local notation "φ" => BinaryGate.phase k
local notation "fresh" s:arg => Tangent.Twin.fixed
  (UniformInterval.draw (modulus (FreeSet.index k)) (WideCenter.radius k)) (Nat.choose (aux k) 2) s
local notation "errs" => ProbComp.sampleIID (Nat.choose (aux k) 2)
  (UniformInterval.draw (modulus (FreeSet.index k)) (WideCenter.radius k))
local notation "r₀" => rounds k
local notation "Mask" => Fin (aux k) → ZMod (QueryCharacter.small k)
local notation "Q" => ZMod (QueryCharacter.small k)
local notation "K₀" => ((k+1:ℕ):ℝ)
local notation "C" => QueryOrbit.count
local notation "Perm" => Equiv.Perm (Fin (aux k))

theorem law (e : Perm) (F : Ks → Tr → ℝ) :
    (𝔼 s : Ks, expectation (fresh s) (fun X ↦ F (rekey k e.symm s) (reorder k e X))) =
      𝔼 s : Ks, expectation (fresh s) (F s) := by
  refine Fintype.expect_equiv (rekey k e.symm) _ _ fun s ↦ ?_
  simp only [Tangent.Twin.fixed,SeedTransform.bind,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  refine Fintype.expect_equiv (OnePairPhase.rows k e.symm) _ _ fun A ↦ ?_
  exact congrArg (expectation errs) (funext fun f ↦
    congrArg (F (rekey k e.symm s)) (OnePairPhase.fixed k e.symm s A f))

theorem inner (e : Perm) (s : Ks) (B : Mask) :
    binaryEmbed s ⬝ᵥ (B ∘ e) = binaryEmbed (rekey k e.symm s) ⬝ᵥ B := by
  unfold dotProduct
  rw [← Equiv.sum_comp e.symm (fun i ↦ (binaryEmbed s : I → Q) i * (B ∘ e) i)]
  simp only [Function.comp_apply,Equiv.apply_symm_apply]
  rfl

theorem phase (e : Perm) (s : Ks) (Y : Row) :
    φ s (restore k e Y) = φ (rekey k e.symm s) Y := by
  rw [restore,BinaryGate.phase,BinaryGate.phase]
  exact congrArg (Y.2 - ·) (OnePairPhase.dot k e.symm s Y.1)

variable (z : ℕ)

noncomputable def amount (V : Map) (c : Col) (b : ℂ) (B : Mask) :=
  𝔼 s : Ks, expectation (fresh s) fun X ↦
    score k z b B s (V (put k c X 0))

theorem matching (V : Map) (c : Col) (b : ℂ) {A B : Mask} (he : C A = C B) :
    mean k z (QueryRoute.run k c B V) c b A = amount k z V c b B := by
  obtain ⟨e,hm⟩ := QueryOrbit.permute A B he
  have ha : A = B ∘ e := funext fun i ↦ ((hm i (e i)).mpr rfl).1
  rw [amount,← law k e]
  unfold QuerySingle.mean
  refine expect_congr rfl fun s _ ↦ ?_
  apply congrArg (expectation (fresh s))
  funext X
  rw [QueryRoute.retained k c X he hm,score,score,phase,ha,inner]

theorem rejected (V : Map) (c : Col) (b : ℂ) {A B : Mask} (he : C A ≠ C B) :
    mean k z (QueryRoute.run k c B V) c b A = 0 := by
  have h0 : mag (0:R) = 0 := by
    have hi := centeredRepr_intCast_natAbs_le (q := p) 0
    rw [Int.cast_zero] at hi
    omega
  have hz (s : Ks) : φ s 0 = 0 := by simp [BinaryGate.phase]
  simp only [QuerySingle.mean,QueryRoute.blank k _ _ he,score,hz,h0,Int.cast_zero,payment,
    mul_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,expectation_const]
  simp

theorem average (hr : 16 ≤ r₀) (V : Map) (c : Col) (b : ℂ) {B : Mask}
    (hb : Balanced B) (ha : 0 ≤ amount k z V c b B) :
    amount k z V c b B ≤
      K₀ * (𝔼 A, mean k z (QueryRoute.run k c B V) c b A) := by
  apply QueryOrbit.recover k hr hb ha
  intro A
  by_cases h : C A = C B
  · rw [ite_eq_left h,matching k z V c b h]
  rw [ite_eq_right h,rejected k z V c b h]

end

/-! ## One predetermined aggregate of the binary secret for each parameter -/

section

variable (k : ℕ)
local notation "p" => modulus (FreeSet.index k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "p₀" => ((modulus (FreeSet.index k)):ℝ)
local notation "r₀" => rounds k
local notation "Q" => ZMod (QueryCharacter.small k)

variable (z : ℕ)

/-- The circuit gets the ordinary helpers with one blank column.
The reference mask is public and constant across all draws. -/
def Better (m l : ℕ) : Prop :=
  ∃ (c : Col) (V : Map) (b : ℂ), Cost k V m ∧ ‖b‖ ≤ 1 ∧
    p₀^2 ≤ (l:ℝ) * amount k z V c b (standard k)

theorem sufficient (hr : 16 ≤ r₀) (P : Polynomial ℕ) {l : ℕ} (h : Better k z (P.eval k) l) :
    QuerySingle.Better k z ((QueryRoute.work P).eval k) (l*(k+1)) := by
  obtain ⟨c,V,b,hv,hb,he⟩ := h
  refine ⟨c,_,b,QueryRoute.build k hr c (standard k) P hv,hb,?_⟩
  have ha : 0 ≤ amount k z V c b (standard k) := by
    by_contra! hu
    have hn := he.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg l) hu.le)
    have hp : 0 < p₀ := by exact_mod_cast NeZero.pos p
    exact (pow_pos hp 2).not_ge hn
  rw [Nat.cast_mul,mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left
    (average k z hr V c b (QueryOrbit.canonical k) ha) (Nat.cast_nonneg _))

end

def Programs : Prop :=
  ∀ c : ℕ, ∃ P Q : Polynomial ℕ, ∀ᶠ k in atTop, Better k (Query.depth c k) (P.eval k) (Q.eval k)

theorem programs (h : Programs) : QuerySingle.Programs := by
  intro c
  obtain ⟨P,Q,hp⟩ := h c
  refine ⟨QueryRoute.work P,Q*(Polynomial.X+1),?_⟩
  filter_upwards [hp,FreeSet.growing.eventually (eventually_ge_atTop 16)] with k hk hr
  rw [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  exact sufficient k _ hr P hk

theorem family (hl : OuterLWE.Secure FreeSet.index aux) (h : Programs) :
    Operational.Reusable noise ∧ Full :=
  QuerySingle.family hl (programs h)

end FormalProof4FHE.LWE.GSWOneCircular.QueryFixed
