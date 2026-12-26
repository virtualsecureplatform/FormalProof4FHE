import Mathlib.Data.Fin.Tuple.Sort
import FormalProof4FHE.LWE.GSWOneCircularNativePathSecurity

/-! # Testing the right factor at batch-dependent thresholds -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativePath
open Prediction
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open HelperEntropy NativeHints
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open NativeShift (Correct)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Q" => ZMod (modulus k)
local notation "q" => modulus k
local notation "big" => ZMod ((modulus k)^(count k))
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (levelRow signal_product at_public at_level product gadgetBlock)
open NativeRadix (second part onBit coefficient number pack unpack unpack_pack)
local notation "stride" => ((N+1)*Wg)
local notation "row" => publicColumn (native k) (n := N) (p := pub)

/-- One copy of the right factor, aligned with the i-th control. -/
def block (s : Ks) (i : Fin N) : Body :=
  gadgetBlock k *ᵥ (fun a ↦ if a.1 = i ∧ Fin.cases true s a.2 = true then 1 else 0)

theorem block_public (s : Ks) (i : Fin N) (j : Fin pub) :
    block k s i (row j) = 0 := at_public k _ _

theorem block_level (s : Ks) (i r : Fin N) (j : Fin (N+1)) (d : Fin Wg) :
    block k s i (levelRow k (r,j) d) =
      (if j = 0 then (2:Q)^d.val else -((2:Q)^d.val)) *
        (if r = i ∧ Fin.cases true s j = true then 1 else 0) :=
  at_level k _ _ _

theorem block_value (s : Ks) (i r : Fin N) (j : Fin (N+1)) (d : Fin Wg) :
    (block k s i (levelRow k (r,j) d)).val =
      if r = i then coefficient k j d * onBit (Fin.cases true s j) else 0 := by
  rw [block_level]
  by_cases h : r = i <;> cases hx : (Fin.cases true s j : Bool) <;> simp [h,coefficient,onBit]

theorem number_block (s : Ks) (i : Fin N) :
    number (block k s i) = q^(stride*i.val) * second k s := by
  rw [number,NativeRadix.split]
  simp only [block_public,ZMod.val_zero,mul_zero,Finset.sum_const_zero,zero_add,block_value]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
    intro r _ hr
    simp [hr])]
  simp only [ite_true]
  unfold NativeRadix.second NativeRadix.part
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp only [levelRow,Fin.val_natAdd,selfKeyColumn,finProdFinEquiv_apply_val,pow_add]
  ring

/-- The scalar first gets split into words. The subtraction on the masks
is independent in each word. -/
def slide (z : ℕ) : Obs :=
  (-(Matrix.of fun i : Fin N ↦ unpack ((q^(stride*i.val)*z : ℕ) : big)),0)

def move (s : Ks) : Obs := slide k (second k s)

theorem move_eq (s : Ks) :
    move k s = (-(Matrix.of (block k s)),0) := by
  have he (x : Body) : unpack ((number x : ℕ) : big) = x := unpack_pack x
  simp only [move,slide,← number_block,he]

theorem correct : Correct k (move k) := by
  apply NativeShift.phase_correct
  intro s
  rw [move_eq,← signal_product]
  simp only [vecMul_neg,sub_neg_eq_add,zero_add]
  funext j
  unfold count errorCount at j
  refine Fin.addCases (fun a ↦ ?_) (fun c ↦ ?_) j
  · refine Eq.trans ?_ (at_public k _ a).symm
    change ∑ i, (binaryEmbed s i:Q) * block k s i (row a) = 0
    simp [block_public]
  have hh (u : Fin N) (v : Fin (N+1)) (d : Fin Wg) :
      (binaryEmbed s ᵥ* Matrix.of (block k s)) (levelRow k (u,v) d) =
      (gadgetBlock k *ᵥ product k s) (levelRow k (u,v) d) := by
    rw [at_level]
    change ∑ i, (binaryEmbed s i:Q) * block k s i (levelRow k (u,v) d) = _
    rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _) (by
      intro i _ hi
      simp [block_level,Ne.symm hi])]
    simp only [block_level,binaryEmbed,product,Worst.PublicRelation.Lifted.factor]
    have hm (a : Q) (b c : Bool) :
        (if b then 1 else 0) * (a * (if True ∧ c then 1 else 0)) =
          a * (if b && c then 1 else 0) := by
      cases b <;> cases c <;> simp
    exact hm _ (s u) (Fin.cases true s v)
  let a := selfKeyPosition N Wg c
  have he : selfKeyColumn a.1 a.2.1 a.2.2 = c := by
    simp only [a,selfKeyColumn,selfKeyPosition,Prod.mk.eta,Equiv.apply_symm_apply]
  simpa only [levelRow,he] using hh a.1 a.2.1 a.2.2

end

/-! ## An ordering and an explicit exponential variation budget -/

section

variable (k : ℕ)

variable {n : ℕ}

def stop (m i : ℕ) : Fin (2^m) := ⟨min i (2^m-1),by
  have hp : 0 < (2:ℕ)^m := by positivity
  omega⟩

noncomputable def enumerate (f : Bits n → ℕ) : Fin (2^n) ≃ Bits n :=
  let e : Fin (2^n) ≃ Bits n := Fintype.equivOfCardEq (by simp [Bits])
  (Tuple.sort (f ∘ e)).trans e

noncomputable def sorted (f : Bits n → ℕ) : Path n n where
  atStep i := enumerate f (stop n i)
  address := (enumerate f).symm
  hit s := by
    have h (u : Fin (2^n)) : stop n u.val = u := by
      apply Fin.ext
      exact min_eq_left (Nat.le_sub_one_of_lt u.isLt)
    rw [h,Equiv.apply_symm_apply]

theorem sorted_mono (f : Bits n → ℕ) : Monotone (f ∘ (sorted f).atStep) := by
  let e : Fin (2^n) ≃ Bits n := Fintype.equivOfCardEq (by simp [Bits])
  intro u v huv
  exact Tuple.monotone_sort (f ∘ e)
    (show stop n u ≤ stop n v from min_le_min_right _ huv)

/-- A convenient sufficient bound. The general estimate keeps the exact
factor of approximately n² in the price of a path. -/
def allowance (i : ℕ) := 2^(remaining i - i)

theorem price_bound {n t : ℕ} (ht : 1 ≤ t) :
    price n (t:ℝ) ≤ (((n+1)^2*t : ℕ) : ℝ) := by
  have he : (1:ℝ) ≤ t := by exact_mod_cast ht
  unfold price
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right he (show 0 ≤ (n:ℝ)+1 by positivity)]

theorem space : ∀ᶠ i in atTop, price (dimension i) (allowance i) ≤ (NativeHints.budget i:ℝ) := by
  let B : Polynomial ℕ := (2*(Polynomial.X+1)^5 + 1)^2
  filter_upwards [eventually_polynomial_lt B,HelperEntropy.space] with i hb hs
  have h1 : (dimension i+1)^2 ≤ 2^i := by
    rw [dim_formula]
    simpa only [B,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_one] using hb.le
  have hi : i ≤ remaining i := (Nat.le_succ i).trans
    ((Nat.le_self_pow (by decide : 5 ≠ 0) _).trans hs)
  apply (price_bound (n := dimension i) (t := allowance i)
    (by unfold allowance; exact Nat.one_le_pow _ _ (by decide))).trans
  apply Nat.cast_le.mpr
  refine (Nat.mul_le_mul_right _ h1).trans_eq ?_
  rw [allowance,← pow_add,Nat.add_sub_of_le hi,NativeHints.budget]

end

/-! ## Testing with batch-dependent thresholds -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k

variable {domain : Set ℕ}

/-- Compare scalar parameters on the same unshifted batch. A jump
of acceptance can occur at any of the cuts in T. Only compare points of the domain. -/
def Steps (domain : Set ℕ) (f : ℕ → ℝ) (T : Finset ℕ) :=
  ∀ u ∈ domain, ∀ v ∈ domain, u ≤ v → f u ≠ f v → ∃ a ∈ T, u < a ∧ a ≤ v

def below (T : Finset ℕ) (u : ℕ) := T.filter fun a ↦ a ≤ u

theorem step_bound (f : ℕ → ℝ) (hf : ∀ z, f z ∈ Set.Icc (0:ℝ) 1)
    (T : Finset ℕ) (ht : Steps domain f T) {u v : ℕ}
    (hu' : u ∈ domain) (hv' : v ∈ domain) (huv : u ≤ v) :
    |f v - f u| ≤ ((below T v).card:ℝ) - (below T u).card := by
  have hs : below T u ⊆ below T v := by
    intro a ha
    obtain ⟨ha,hu⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨ha,hu.trans huv⟩
  by_cases he : f u = f v
  · rw [he,sub_self,abs_zero]
    exact sub_nonneg.mpr (Nat.cast_le.mpr (Finset.card_le_card hs))
  obtain ⟨a,ha,hu,hv⟩ := ht u hu' v hv' huv he
  have hl : (below T u).card + 1 ≤ (below T v).card := by
    apply Finset.card_lt_card
    exact ⟨hs,fun h ↦ hu.not_ge (Finset.mem_filter.mp
      (h (Finset.mem_filter.mpr ⟨ha,hv⟩))).2⟩
  have hh : ((below T u).card:ℝ) + 1 ≤ (below T v).card := by exact_mod_cast hl
  obtain ⟨hu₀,hu₁⟩ := hf u
  obtain ⟨hv₀,hv₁⟩ := hf v
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem steps_variation (f : ℕ → ℝ) (hf : ∀ z, f z ∈ Set.Icc (0:ℝ) 1)
    (T : Finset ℕ) (ht : Steps domain f T) (x : ℕ → ℕ) (hx : Monotone x)
    (hin : ∀ i, x i ∈ domain) (m : ℕ) :
    variation (f ∘ x) m ≤ T.card := by
  change ∑ i ∈ Finset.range m, |f (x (i+1)) - f (x i)| ≤ _
  refine (Finset.sum_le_sum (fun i _ ↦ step_bound f hf T ht
    (hin i) (hin (i+1)) (hx (Nat.le_succ i)))).trans ?_
  rw [Finset.sum_range_sub (fun i ↦ ((below T (x i)).card:ℝ))]
  exact (sub_le_self _ (by positivity)).trans (Nat.cast_le.mpr
    (Finset.card_le_card (Finset.filter_subset _ _)))

noncomputable def response (D : offer) (X : Obs) (z : ℕ) :=
  Pr[= true | D (save (X + slide k z))].toReal

def StepTest (D : offer) :=
  ∀ X, ∃ T : Finset ℕ, T.card ≤ allowance k ∧
    Steps (Set.range (NativeRadix.second k)) (response k D X) T

theorem step_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P)
    (h : ∀ᶠ i in atTop, StepTest i (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply path_secure hl P D hd
  filter_upwards [h,space] with i hi hb
  refine ⟨move i,dimension i,sorted (NativeRadix.second i),(allowance i:ℝ),correct i,hb,?_⟩
  intro X
  obtain ⟨T,ht,ha⟩ := hi X
  let f := NativeRadix.second i
  let x := f ∘ (sorted f).atStep
  have hv (z : ℕ) : response i (D i) X z ∈ Set.Icc (0:ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg,ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one⟩
  change variation (response i (D i) X ∘ x) (2^dimension i) ≤ _
  exact (steps_variation _ hv T ha x (sorted_mono f)
    (fun u ↦ ⟨(sorted f).atStep u,rfl⟩) _).trans (Nat.cast_le.mpr ht)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativePath
