import FormalProof4FHE.LWE.GSWOneCircularPairMarkersReference

/-! # Security from certificates small on uniform inputs -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PairMarkers
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux)
open PrecisionBudget (span)

open UniformCharge (eval)

/-! ## Certificates read from the stored key -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "Obs" => HelperEntropy.Observation k
local notation "L" => span k
local notation "Pair" => Fin (dimension k) × Fin (dimension k)
local notation "M" => (FreeSet.amount k * (FreeSet.amount k - 1))

/-- The free data and all reference words determine the complete stored input. -/
theorem recover (x y : Obs) (h : (stored k).free x = (stored k).free y)
    (he : ∀ p, (stored k).pair x p = (stored k).pair y p) : x = y := by
  have hu : residual k x.2 = residual k y.2 := congrArg Prod.snd h
  have ht := congrArg Prod.fst h
  refine Prod.ext ht ?_
  funext c
  have hx := congrFun hu c
  unfold residual at hx
  cases ha : NativeHints.address k c with
  | none => simpa only [ha] using hx
  | some a =>
    rcases a with ⟨i,j,l⟩
    have hp : x.2 (first k i j) = y.2 (first k i j) := he (i,j)
    by_cases hb : c = first k i j
    · exact hb.symm ▸ hp
    simp only [ha,hb,↓reduceIte,hp] at hx
    split at hx
    · exact sub_left_inj.mp hx
    exact hx

noncomputable def failures (S : Obs → Finset Pair) : ℝ :=
  𝔼 y, if L^2 * (M * (S y).card) ≤ N * (N-1) then (0:ℝ) else 1

def Marks (D : Pair → offer) (S : Obs → Finset Pair) :=
  ∀ p y, eval k (D p) y = if p ∈ S y then 1 else 0

def Determines (S : Obs → Finset Pair) (F : offer) :=
  ∀ y x, (stored k).free x = (stored k).free y →
    (∀ p ∈ S y, (stored k).pair x p = (stored k).pair y p) → eval k F x = eval k F y

theorem covers {S : Obs → Finset Pair} {D : Pair → offer} {F : offer}
    (hd : Marks k D S) (hs : Determines k S F) : Covers k (stored k) D F := by
  intro y x he hne
  have h : ¬ ∀ p ∈ S y, (stored k).pair x p = (stored k).pair y p :=
    fun he' ↦ hne (hs y x he he')
  obtain ⟨p,hp'⟩ := not_forall.mp h
  obtain ⟨hp,hn⟩ := Classical.not_imp.mp hp'
  unfold price
  let f (i : Pair) := if (stored k).pair x i ≠ (stored k).pair y i then eval k (D i) y else 0
  have h0 (i : Pair) (_ : i ∈ Finset.univ) : 0 ≤ f i := by
    unfold f
    split
    · exact ENNReal.toReal_nonneg
    exact le_rfl
  have h1 : f p = 1 := by rw [show f p = eval k (D p) y from ite_eq_left hn,hd,ite_eq_left hp]
  refine (h1.ge.trans (Finset.single_le_sum h0 (Finset.mem_univ p))).trans ?_
  apply le_of_eq
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold f
  congr 1

theorem rare {S : Obs → Finset Pair} {D : Pair → offer} (hd : Marks k D S) :
    tail k D ≤ failures k S := by
  refine Finset.expect_le_expect fun y _ ↦ ?_
  have he : total k D y ≤ ((S y).card:ℝ) := by
    calc
      _ ≤ ∑ p, if p ∈ S y then (1:ℝ) else 0 := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [hd]
        split_ifs <;> norm_num
      _ = _ := by rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
          Finset.sum_const,nsmul_eq_mul,mul_one]
  by_cases h : L^2 * (M * (S y).card) ≤ N * (N-1)
  · have hw : Within k D y := by
      unfold Within
      refine le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)) (sq_nonneg _)) ?_
      exact_mod_cast h
    rw [ite_eq_left hw,ite_eq_left h]
  rw [ite_eq_right h]
  split <;> norm_num

end

/-! ## Security from small marker sets on uniform inputs -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "sets" => PositiveSet.sets k
local notation "Pair" => Fin (dimension k) × Fin (dimension k)
local notation "M" => (FreeSet.amount k * (FreeSet.amount k - 1))

/-- The probability budget is measured on uniform inputs only. -/
def Admits (b : ℕ) (ρ : ℝ) (F : offer) :=
  ∃ (U V : Type) (r : Reads k U V) (D : Pair → offer),
    (∀ p, Mixture wire (D p) b) ∧ Covers k r D F ∧ tail k D ≤ ρ

theorem certified (hk : FreeSet.Ready k) (P : Polynomial ℕ)
    (F : offer) {ρ : ℝ} (h : Admits k (P.eval k) ρ F) :
    UniformCharge.Certified k P 2 ((k+1:ℝ)^2 * ρ) F := by
  obtain ⟨U,V,r,D,hd,he,ht⟩ := h
  have : Nonempty sets := IntervalOrder.nonempty k (PositiveSet.plenty k hk)
  have hp : 0 < N := by
    rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
    positivity
  let : Nonempty (Fin N) := ⟨⟨0,hp⟩⟩
  obtain ⟨hm,hm',hj⟩ := room k hk
  exact ⟨Pair,inferInstance,inferInstance,M,tag k,D,hm,hm',hj,hd,valid k r D F he,
    (bound k hk D).trans (mul_le_mul_of_nonneg_left ht (by positivity))⟩

end

theorem secure (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (F : Observers) (hf : Small F P) {ρ : ℕ → ℝ}
    (hr : negligible (fun i ↦ ENNReal.ofReal (ρ i)))
    (hc : ∀ᶠ i in atTop, Admits i (P.eval i) (ρ i) (F i)) :
    DigitSlice.Secure noise F := by
  refine UniformCharge.secure hl P F hf
    (ρ := fun i ↦ (↑(((Polynomial.X + 1)^2 : Polynomial ℕ).eval i : ℕ) : ℝ) * ρ i)
    (scaled ((Polynomial.X + 1)^2) (f := ρ) hr) 2 ?_
  filter_upwards [hc,FreeSet.ready] with i hh hi
  rw [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,
    Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  exact certified i hi P (F i) hh

/-! ## Security from the number of reference words recorded -/

section
variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "R" => ZMod (modulus k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Pair" => Fin (dimension k) × Fin (dimension k)

def Records (b : ℕ) (ρ : ℝ) (F : offer) :=
  ∃ (S : Obs → Finset Pair) (D : Pair → offer), (∀ p, Mixture wire (D p) b) ∧
    Marks k D S ∧ Determines k S F ∧ failures k S ≤ ρ

theorem recorded {b : ℕ} {ρ : ℝ} {F : offer} (h : Records k b ρ F) :
    Admits k b ρ F := by
  obtain ⟨S,D,hd,hm,hs,ht⟩ := h
  exact ⟨Obs,R,stored k,D,hd,covers k hm hs,(rare k hm).trans ht⟩

end

theorem records (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (F : Observers) (hf : Small F P) {ρ : ℕ → ℝ}
    (hr : negligible (fun i ↦ ENNReal.ofReal (ρ i)))
    (hc : ∀ᶠ i in atTop, Records i (P.eval i) (ρ i) (F i)) :
    DigitSlice.Secure noise F := by
  refine secure hl P F hf hr ?_
  filter_upwards [hc] with i hh
  exact recorded i hh

end FormalProof4FHE.LWE.GSWOneCircular.PairMarkers
