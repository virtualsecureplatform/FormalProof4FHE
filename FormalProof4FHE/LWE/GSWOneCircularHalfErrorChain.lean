import FormalProof4FHE.LWE.GSWOneCircularBitContractionWires

/-! # Refining an encrypted bit by two contractions per level -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HalfError
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open NativeResize (ready)
open RecycleVariance (error)
open FreeSet (aux rounds)

open IntervalOrdinary (ordinary)

open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open PrecisionBudget (span)

open OnePairPhase (Cost)

open OnePairPhase (error)

open RefreshStep (Near liftBit)

open PublicRefresh (withRow recoder)

open BitContraction (Ignores Packed Coin)

/-! ## An explicit schedule of two fresh bit contractions per level -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "w" => width (FreeSet.index k)
local notation "E₀" => WideCenter.radius k
local notation "broad" => SmudgedRow.tolerance k
local notation "mid" => (width (FreeSet.index k)/3/3)
local notation "steps" => (width (FreeSet.index k)-3-width (FreeSet.index k)/3/3)

def targetAt (i : ℕ) := 2^(w-3-i)
def margin (i : ℕ) := 2^(w-3-i-3)
def levels := steps

structure Ready : Prop extends smudged : SmudgedRow.Ready k where
  room : 5 ≤ mid
  small : 4*B ≤ E₀

theorem of_large (hr : 90 ≤ rounds k) (hk : 3 ≤ k) (hh : SmudgedRow.Ready k) :
    Ready k := by
  have hr₀ : rounds k ≤ span k := Nat.log_le_self _ _
  have hr₁ : rounds k ≤ w :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < span k)).trans (FreeSet.below k)
  have hb : B ≤ (k+1)^4 :=
    Nat.pow_le_pow_left (Nat.succ_le_succ (FreeSet.below_outer k)) _
  have hp : (k+1)^5 ≤ E₀ := WideCenter.power k 5 (by omega) hr
  rw [pow_succ'] at hp
  exact ⟨hh,by omega,(Nat.mul_le_mul (by omega) hb).trans hp⟩

theorem ready : ∀ᶠ i in atTop, Ready i := by
  filter_upwards [FreeSet.growing.eventually (eventually_ge_atTop 90),eventually_ge_atTop 3,
    SmudgedRow.ready] with i hr hi hh using of_large i hr hi hh

theorem level_bound : levels k ≤ w := by unfold levels; omega

theorem initial (hr : Ready k) : broad / 2 ≤ targetAt k 0 := by
  have hw := hr.large
  have he : targetAt k 0 = 4*2^(w-5) := by
    rw [targetAt,Nat.sub_zero,show (4:ℕ) = 2^2 by decide,← pow_add,
      show 2+(w-5) = w-3 by omega]
  unfold SmudgedRow.tolerance
  omega

theorem final_eq (hr : Ready k) : targetAt k (levels k) = E₀ := by
  have hw := hr.large
  change 2^(w-3-steps) = 2^mid
  congr 1
  omega

theorem halve (hr : Ready k) {i : ℕ} (hi : i < levels k) :
    targetAt k i = 8*margin k i ∧ targetAt k (i+1) = 4*margin k i ∧ B ≤ margin k i := by
  have hw := hr.room
  unfold levels at hi
  have h₁ : targetAt k i = 8*margin k i := by
    rw [targetAt,margin,show (8:ℕ) = 2^3 by decide,← pow_add,
      show 3+(w-3-i-3) = w-3-i by omega]
  have h₂ : targetAt k (i+1) = 4*margin k i := by
    rw [targetAt,margin,show (4:ℕ) = 2^2 by decide,← pow_add,
      show 2+(w-3-i-3) = w-3-(i+1) by omega]
  have h₃ : E₀ ≤ targetAt k (i+1) := by
    change 2^mid ≤ 2^(w-3-(i+1))
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₄ := hr.small
  exact ⟨h₁,h₂,by omega⟩

end

/-! ## Bookkeeping for disjoint ordinary sample columns -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "t" => (width (FreeSet.index k)/3)
local notation "p" => modulus (FreeSet.index k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "broad" => SmudgedRow.tolerance k

/-- The slots j are for the outer recoder. The slots l are for the
successive contraction calls within a refresh. -/
structure Pool (c : Col) (j l : ℕ → Col) : Prop where
  apart : ∀ i, j i ≠ c
  distinct : ∀ i < t, ∀ v < t, i ≠ v → j i ≠ j v
  spare : ∀ i < 2*levels k, l i ≠ c
  disjoint : ∀ i < 2*levels k, ∀ v < t, j v ≠ l i
  separate : ∀ i < 2*levels k, ∀ v < 2*levels k, i ≠ v → l v ≠ l i

def Free (j l : ℕ → Col) (i : ℕ) (F : Map) :=
  (∀ v < t, Ignores k (j v) F) ∧ (∀ v, i ≤ v → v < 2*levels k → Ignores k (l v) F)

def Contracts (c : Col) (j l : ℕ → Col) (a : ℕ) (ε : ℝ) (r : ℕ) :=
  ∃ F : Map, Free k j l 0 F ∧ Cost k F a ∧ BitContraction.risk k c r (r/2) F ≤ ε

def Scheduled (r : ℕ) :=
  r = broad ∨ ∃ i < levels k, r = 12*margin k i ∨ r = 8*margin k i

def Supply (c : Col) (j l : ℕ → Col) (a : ℕ) (ε : ℝ) :=
  ∀ r, Scheduled k r → Contracts k c j l a ε r

theorem ignores {c : Col} {j l : ℕ → Col} (hj : Pool k c j l)
    {i : ℕ} (hi : i < 2*levels k) {F G : Map} (hf : Free k j l i F)
    (hg : Free k j l 0 G) (m : ℕ) (u : Coin m) :
    Free k j l (i+1) (BitContraction.join k c (l i) m u F G) := by
  constructor
  · intro v hv
    exact BitContraction.preserves k (hj.spare i hi) (hj.apart v) (hj.disjoint i hi v hv)
      (hf.1 v hv) (hg.1 v hv) m u
  intro v hv h
  exact BitContraction.preserves k (hj.spare i hi) (hj.spare v h)
    (hj.separate i hi v h (by omega)) (hf.2 v (by omega) h) (hg.2 v (by omega) h) m u

theorem monotone {b e : ℕ} (h : b ≤ e) (c : Col) (r : ℕ) (F : Map) :
    BitContraction.risk k c r e F ≤ BitContraction.risk k c r b F := by
  refine Finset.expect_le_expect fun s _ ↦ ?_
  refine UniversalShuffle.integrate _ fun X ↦ ?_
  refine Finset.expect_le_expect fun v _ ↦ ?_
  let Y := withRow k c X F (BitContraction.sample k r s v)
  by_cases hb : Near s Y (liftBit p v.2.1) b
  · have he : Near s Y (liftBit p v.2.1) e := Nat.le_trans hb h
    rw [BitContraction.missAt,BitContraction.missAt,ite_eq_left hb,ite_eq_left he]
  conv_rhs => rw [BitContraction.missAt,ite_eq_right hb]
  exact (BitContraction.span_miss k _ _ _ _).2

end

/-! ## A sequence of factor-two average error contractions -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "broad" => SmudgedRow.tolerance k

def Reaches (c : Col) (j l : ℕ → Col) (P : Polynomial ℕ) (ε : ℝ) (i b : ℕ) :=
  ∃ F : Map, Free k j l i F ∧ Packed k c F ((i+1)*(BitContraction.stage P).eval k) ∧
    BitContraction.risk k c broad b F ≤ (1+24*(i:ℝ))*ε

theorem begin_chain (hr : Ready k) {c : Col} {j l : ℕ → Col} (P : Polynomial ℕ) {ε : ℝ}
    (hs : Supply k c j l (P.eval k) ε) : Reaches k c j l P ε 0 (targetAt k 0) := by
  obtain ⟨F,hf,hg,hp⟩ := hs broad (Or.inl rfl)
  refine ⟨F,hf,?_,?_⟩
  · simpa using BitContraction.base k c P hg
  simpa using (monotone k (initial k hr) c broad F).trans hp

theorem add_stage {c : Col} {j l : ℕ → Col} (hj : Pool k c j l)
    (P : Polynomial ℕ) {ε : ℝ} {i r b m : ℕ}
    (hi : i < 2*levels k) (hb : b+B+m ≤ r) (hm : r ≤ 12*m)
    (h₁ : Reaches k c j l P ε i b) (h₂ : Contracts k c j l (P.eval k) ε r) :
    Reaches k c j l P ε (i+1) (r/2) := by
  obtain ⟨F,hf,ht,hp⟩ := h₁
  obtain ⟨G,hg,hu,hq⟩ := h₂
  obtain ⟨u,hv⟩ := BitContraction.compose k (hj.spare i hi)
    (hf.2 i (le_refl _) hi) (hg.2 i (Nat.zero_le _) hi) hm hb broad (r/2)
  refine ⟨_,ignores k hj hi hf hg m u,?_,hv.trans ?_⟩
  · rw [Nat.succ_mul (i+1)]
    exact BitContraction.extend k (l i) m u P ht hu
  refine (add_le_add hp (mul_le_mul_of_nonneg_left hq (by norm_num))).trans ?_
  push_cast
  exact le_of_eq (by ring)

theorem chain (hr : Ready k) {c : Col} {j l : ℕ → Col} (hj : Pool k c j l)
    (P : Polynomial ℕ) {ε : ℝ} (hs : Supply k c j l (P.eval k) ε)
    {i : ℕ} (hi : i ≤ levels k) : Reaches k c j l P ε (2*i) (targetAt k i) := by
  induction i with
  | zero => exact begin_chain k hr P hs
  | succ i ih =>
    obtain ⟨h₁,h₂,h₃⟩ := halve k hr hi
    have ha := hs (12*margin k i) (Or.inr ⟨i,hi,Or.inl rfl⟩)
    have hb := hs (8*margin k i) (Or.inr ⟨i,hi,Or.inr rfl⟩)
    have h₄ := add_stage k hj P (m := margin k i) (by omega) (by omega) (le_refl _)
      (ih (by omega)) ha
    have h₅ := add_stage k hj P (m := margin k i) (by omega) (by omega) (by omega) h₄ hb
    rw [show 2*(i+1) = 2*i+1+1 by omega,show targetAt k (i+1) = 8*margin k i / 2 by omega]
    exact h₅

end

end FormalProof4FHE.LWE.GSWOneCircular.HalfError
