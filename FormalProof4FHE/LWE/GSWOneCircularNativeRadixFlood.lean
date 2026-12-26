import FormalProof4FHE.LWE.GSWOneCircularNativeRadixCodec

/-! # Interval noise and the exact product in the original column order -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeRadix
open Prediction

section

variable {m q : ℕ} [NeZero q]
local notation "X" => ZMod q
local notation "Words" => Fin m → ZMod q

open OracleComp BoundedMoment
open scoped FormalProof4FHE ENNReal
open PartialSearch (event)
variable {α : Type} [Fintype α]
local notation "Items" => α → (Fin m → ZMod q)
local notation "K" => Fintype.card α
variable (t l : ℕ)
local notation "wide" => UniformInterval.sample q t l
local notation "cost" => ((Fintype.card α : ℝ) / (2 * (t:ℝ) + 1) + 2 * (1/2:ℝ)^l)
local notation "iid" => ProbComp.sampleIID m (UniformInterval.sample q t l)

theorem single (v : ℕ) (hv : v ≤ K) (d : X → ProbComp Bool) :
    |(expectation wide (fun x ↦ Pr[= true | d ((v:X)+x)].toReal)) -
      expectation wide (fun x ↦ Pr[= true | d x].toReal)| ≤ cost := by
  have h := UniformInterval.sample_shift_le_centered q t l (v:X)
  have hx := (TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le (q := q) v).trans hv
  have ht := (tvDist_bind_right_le d _ _).trans h
  simp only [map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind] at ht
  have hh := (abs_probOutput_toReal_sub_le_tvDist _ _).trans ht
  simp only [event] at hh
  refine hh.trans ?_
  gcongr

noncomputable def acceptance (f : Items) (d : (Words) → ProbComp Bool) (j : ℕ) :=
  expectation iid fun e ↦ Pr[= true | d (stage f j e)].toReal

theorem step (f : Items) (d : (Words) → ProbComp Bool) (j : Fin m) :
    |acceptance t l f d (j.val+1) - acceptance t l f d j.val| ≤ cost := by
  unfold acceptance
  rw [NativeBias.refresh _ j,NativeBias.refresh _ j (fun e ↦ Pr[= true | d (stage f j.val e)].toReal)]
  refine NativeBias.iid_average _ _ _ fun e _ ↦ ?_
  simp only [update]
  exact single t l _ (carry_le f e j)
    (fun v ↦ d (stage f j.val (Function.update e j v)))

/-- Packing before addition and adding before packing differ by at
most the usual interval shift cost, with one unit per summand. -/
theorem flood (f : Items) (d : (Words) → ProbComp Bool) :
    |(expectation iid fun e ↦ Pr[= true | d (unpack ((∑ t, pack (f t)) + pack e))].toReal) -
      expectation iid (fun e ↦ Pr[= true | d ((∑ t, f t) + e)].toReal)| ≤
      Reduction.loss m t l K := by
  have h (i : ℕ) (hi : i ≤ m) :
      |acceptance t l f d i - acceptance t l f d 0| ≤ (i:ℝ) * cost := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add_comm ((i:ℝ) * _)]
      exact (abs_sub_le _ (acceptance t l f d i) _).trans
        (add_le_add (step t l f d ⟨i,hi⟩) (ih (by omega)))
  simpa only [acceptance,finish,start,Reduction.loss] using h m le_rfl

end

/-! ## The stored signal is a product of two affine integers -/

section

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal
open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open HelperEntropy NativeHints
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "pub" => publicSamples k
local notation "Q" => ZMod (modulus k)
local notation "q" => modulus k
local notation "big" => ZMod ((modulus k)^(count k))
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (levelRow signal_product at_public at_level product)
local notation "stride" => ((N+1)*Wg)
local notation "row" => publicColumn (native k) (n := N) (p := pub)

def onBit (b : Bool) : ℕ := if b then 1 else 0

def coefficient (j : Fin (N+1)) (d : Fin Wg) :=
  (if j = 0 then (2:Q)^d.val else -((2:Q)^d.val)).val

/-- The same key bit multiplies every word in one control. -/
theorem signal_word (s : Ks) (i : Fin N) (j : Fin (N+1)) (d : Fin Wg) :
    (sig s (levelRow k (i,j) d)).val =
      onBit (s i) * (coefficient k j d * onBit (Fin.cases true s j)) := by
  rw [← signal_product,at_level]
  simp only [product,Worst.PublicRelation.Lifted.factor]
  have he (b c : Bool) (a : Q) :
      (a * (if b && c then 1 else 0)).val = onBit b * (a.val * onBit c) := by
    cases b <;> cases c <;> simp [onBit]
  exact he (s i) (Fin.cases true s j) _

theorem signal_public (s : Ks) (i : Fin pub) : (sig s (row i)).val = 0 := by
  rw [← signal_product,at_public,ZMod.val_zero]

def first (s : Ks) := ∑ i : Fin N, q^(stride*i.val) * onBit (s i)

def part (j : Fin (N+1)) :=
  ∑ d : Fin Wg, q^(pub+(d.val+Wg*j.val)) * coefficient k j d

def second (s : Ks) := ∑ j : Fin (N+1), part k j * onBit (Fin.cases true s j)

theorem affine (s : Ks) : second k s =
    part k 0 + ∑ j : Fin N, part k j.succ * onBit (s j) := by
  rw [second,Fin.sum_univ_succ]
  simp only [Fin.cases_zero,Fin.cases_succ,show onBit true = 1 by rfl,mul_one]

theorem split (f : Fin M → ℕ) :
    ∑ c, f c =
      ∑ i : Fin pub, f (row i) +
      ∑ i : Fin N, ∑ j : Fin (N+1), ∑ d : Fin Wg, f (levelRow k (i,j) d) := by
  unfold count errorCount at f ⊢
  rw [Fin.sum_univ_add,← finProdFinEquiv.sum_comp
    (fun c : Fin (N*stride) ↦ f (Fin.natAdd pub c)),Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← finProdFinEquiv.sum_comp,Fintype.sum_prod_type]
  rfl

/-- Multiplication of two affine functions of the binary secret gives
the complete signal in the native order, with no modular error. -/
theorem exact_product (s : Ks) : number (sig s) = first k s * second k s := by
  rw [number,split]
  simp only [signal_public,mul_zero,Finset.sum_const_zero,zero_add,signal_word]
  unfold first second part
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp only [levelRow,Fin.val_natAdd,selfKeyColumn,finProdFinEquiv_apply_val,pow_add]
  ring

def shift (s : Ks) : big := (first k s:big) * (second k s:big)

theorem pack_signal (s : Ks) : pack (sig s) = shift k s := by
  rw [pack,exact_product,Nat.cast_mul,shift]

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeRadix
