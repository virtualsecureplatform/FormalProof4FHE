import FormalProof4FHE.LWE.GSWOneCircularHalfErrorChain

/-! # From average error halving to the full fresh stored GSW game -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HalfError
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ActiveSet (Full)
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open NativeResize (ready)
open NativeTriangle (test)
open RecycleVariance (error)
open FreeSet (aux rounds)

open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open OnePairPhase (target Cost)
open ExactFamily (limit)

open OnePairPhase (error)

open BitContraction (Ignores)

/-! ## A sufficient fresh-bit criterion using only factor-two contractions -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "n" => Nat.choose (aux k) 2
local notation "t" => (width (FreeSet.index k)/3)
local notation "regular" => OuterLWE.Secure FreeSet.index aux
local notation "Col" => Fin (Nat.choose (aux k) 2)

noncomputable def total (P : Polynomial ℕ) :=
  (2*(Polynomial.X+1)^2+1)*BitContraction.stage P

theorem budget (P : Polynomial ℕ) :
    (2*levels k+1)*(BitContraction.stage P).eval k ≤ (total P).eval k := by
  have hw : levels k ≤ (k+1)^2 := (level_bound k).trans (IntervalTriangle.widths k).2.2
  simp only [total,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_ofNat,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one]
  exact Nat.mul_le_mul_right _ (by omega)

def Available (z a : ℕ) :=
  ∃ (c : Col) (j l : ℕ → Col) (ε : ℝ), Pool k c j l ∧ Supply k c j l a ε ∧
    16 * (n:ℝ) * ↑(t:ℕ) * ((1+24*((2*levels k:ℕ):ℝ))*ε) ≤ (limit z k : ℝ)+1

theorem sufficient (hr : Ready k) (z : ℕ) (P : Polynomial ℕ)
    (hs : Available k z (P.eval k)) : AverageRefresh.Available k z ((total P).eval k) := by
  obtain ⟨c,j,l,ε,hj,ht,he⟩ := hs
  obtain ⟨F,hf,hg,hp⟩ := chain k hr hj P ht (le_refl (levels k))
  rw [final_eq k hr,BitContraction.identity] at hp
  have hu := BitContraction.read k hg
  exact ⟨c,j,F,⟨hj.apart,hj.distinct,hf.1⟩,
    ⟨fun i ↦ (hu.1 i).budget (budget k P),hu.2.budget (budget k P)⟩,
    (mul_le_mul_of_nonneg_left hp (by positivity)).trans he⟩

end

section
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem family (hl : regular) (z : ℕ) (P : Polynomial ℕ)
    (hs : ∀ᶠ i in atTop, Available i z (P.eval i)) : Operational.Reusable noise ∧ Full := by
  refine AverageRefresh.family hl z (total P) ?_
  filter_upwards [ready,hs] with i hi hh using sufficient i hi z P hh

end

/-! ## All additional zero samples fit in the first d columns -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "w" => width (FreeSet.index k)
local notation "t" => (width (FreeSet.index k)/3)
local notation "Col" => Fin (Nat.choose (aux k) 2)

theorem actual_size (h : 90 ≤ rounds k) : 28*w ≤ d := by
  unfold FreeSet.aux
  exact Nat.mul_le_mul_right _ (by omega)

theorem count_ok (hr : Ready k) (h : 90 ≤ rounds k) :
    1+t+2*levels k ≤ d ∧ d ≤ n := by
  have hw := hr.large
  have hl := level_bound k
  have hd := actual_size k h
  refine ⟨by omega,?_⟩
  rw [Nat.choose_two_right,Nat.le_div_iff_mul_le (by decide)]
  exact Nat.mul_le_mul_left _ (by omega)

theorem capacity (hr : Ready k) (h : 90 ≤ rounds k) :
    16*n*t*(1+24*(2*levels k)) ≤ d^4 := by
  have hw := hr.large
  have hd := actual_size k h
  have hl := level_bound k
  have hx : 16*t*(1+24*(2*levels k)) ≤ d^2 := by
    calc
      _ ≤ 16*w*(49*w) := Nat.mul_le_mul (by omega) (by omega)
      _ = (28*w)^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left hd _
  calc
    _ = n*(16*t*(1+24*(2*levels k))) := by ring
    _ ≤ d^2*d^2 := Nat.mul_le_mul (Nat.choose_le_pow _ _) hx
    _ = _ := by ring

theorem slots (hr : Ready k) (h : 90 ≤ rounds k) {c : Col} (hc : c.val = 0) :
    ∃ j l : ℕ → Col, Pool k c j l ∧
      (∀ i < t, 0 < (j i).val ∧ (j i).val < d) ∧
      ∀ i < 2*levels k, 0 < (l i).val ∧ (l i).val < d := by
  obtain ⟨hd,hn⟩ := count_ok k hr h
  have hw := hr.large
  let j : ℕ → Col := fun i ↦ ⟨1 + min i (t-1),by omega⟩
  let l : ℕ → Col := fun i ↦ ⟨1+t + min i (2*levels k-1),by
    have := level_bound k
    have := actual_size k h
    omega⟩
  refine ⟨j,l,⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro i e
    have hh := congrArg Fin.val e
    simp only [j] at hh
    omega
  · intro i hi v hv he e
    have hh := congrArg Fin.val e
    simp only [j] at hh
    omega
  · intro i hi e
    have hh := congrArg Fin.val e
    simp only [l] at hh
    omega
  · intro i hi v hv e
    have hh := congrArg Fin.val e
    simp only [j,l] at hh
    omega
  · intro i hi v hv he e
    have hh := congrArg Fin.val e
    simp only [l] at hh
    omega
  · intro i hi
    simp only [j]
    omega
  intro i hi
  simp only [l]
  omega

end

/-! ## A factor-two error test with failure at most one over d to the fourth -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "w" => width (FreeSet.index k)
local notation "t" => (width (FreeSet.index k)/3)
local notation "regular" => OuterLWE.Secure FreeSet.index aux
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "E₀" => WideCenter.radius k
local notation "broad" => SmudgedRow.tolerance k
local notation "mid" => (width (FreeSet.index k)/3/3)

theorem range (hr : Ready k) {r : ℕ} (hs : Scheduled k r) : 2*E₀ ≤ r ∧ r ≤ broad := by
  have hw := hr.large
  have hm := hr.room
  have h₀ : 8*E₀ ≤ 2^(w-5) := by
    change 8*2^mid ≤ 2^(w-5)
    rw [show (8:ℕ) = 2^3 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rcases hs with rfl | ⟨i,hi,he⟩
  · unfold SmudgedRow.tolerance
    omega
  obtain ⟨h₁,h₂,_⟩ := halve k hr hi
  have ha : E₀ ≤ targetAt k (i+1) := by
    rw [← final_eq k hr,targetAt,targetAt]
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hi _)
  have hb : targetAt k i ≤ 4*2^(w-5) := by
    rw [targetAt,show (4:ℕ) = 2^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold SmudgedRow.tolerance
  omega

/-- A fresh uniform bit is the only nonzero input. For radius r,
the target radius is floor (r/2). Different radii may use different
circuits. Columns numbered 1 through d−1 are reserved. -/
def Testable (a : ℕ) :=
  ∃ c : Col, c.val = 0 ∧ ∀ r, 2*E₀ ≤ r → r ≤ broad →
    ∃ F : Map, (∀ v : Col, 0 < v.val → v.val < d → Ignores k v F) ∧ Cost k F a ∧
      (d:ℝ)^4 * BitContraction.risk k c r (r/2) F ≤ 1

theorem enough (hr : Ready k) (h : 90 ≤ rounds k) {a : ℕ} (hs : Testable k a) :
    Available k 0 a := by
  obtain ⟨c,hc,hf⟩ := hs
  obtain ⟨j,l,hj,h₁,h₂⟩ := slots k hr h hc
  have hd : 0 < d := by have := hr.large; have := actual_size k h; omega
  have hx : (0:ℝ) < (d:ℝ)^4 := by positivity
  refine ⟨c,j,l,1/(d:ℝ)^4,hj,?_,?_⟩
  · intro r hs
    obtain ⟨F,hg,hu,hp⟩ := hf r (range k hr hs).1 (range k hr hs).2
    exact ⟨F,⟨fun i hi ↦ hg _ (h₁ i hi).1 (h₁ i hi).2,
      fun i _ hi ↦ hg _ (h₂ i hi).1 (h₂ i hi).2⟩,hu,(le_div_iff₀' hx).mpr hp⟩
  have he : (16:ℝ) * (n:ℝ) * ↑(t:ℕ) * (1+24*((2*levels k:ℕ):ℝ)) ≤ (d:ℝ)^4 := by
    exact_mod_cast capacity k hr h
  rw [← mul_assoc,← mul_div_assoc,mul_one]
  exact ((div_le_one hx).mpr he).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))

end

section
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem fresh (hl : regular) (P : Polynomial ℕ)
    (hs : ∀ᶠ i in atTop, Testable i (P.eval i)) : Operational.Reusable noise ∧ Full := by
  refine family hl 0 P ?_
  filter_upwards [ready,FreeSet.growing.eventually (eventually_ge_atTop 90),hs]
    with i hi hr hh using enough i hi hr hh

end

end FormalProof4FHE.LWE.GSWOneCircular.HalfError
