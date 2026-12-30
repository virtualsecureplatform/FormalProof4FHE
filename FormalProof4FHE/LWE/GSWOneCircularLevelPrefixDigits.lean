import FormalProof4FHE.LWE.GSWOneCircularLevelUniformSecurity

/-! # Sensitivity of a function of the upper phase digits -/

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
open TriangleCenter (center)
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate

open OnePairPhase (change)

open BinaryGate (shift)

open LevelUniform (Centered Smooth)

/-! ## Mean change of a bounded function of the high digits -/

section
variable {M N B : ℕ} [NeZero M] (hp : M = N*B)
local notation "G" => ZMod M
local notation "J" => Fin N
local notation "L" => Fin B

def words : J × L ≃ G :=
  finProdFinEquiv.trans ((finCongr hp.symm).trans (ZMod.finEquiv M).toEquiv)

theorem words_val (j : J) (r : L) :
    (words hp (j,r)).val = r.val + B*j.val := by
  rw [← finProdFinEquiv_apply_val (j,r)]
  cases M with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m => rfl

def high (x : G) := ((words hp).symm x).1

theorem high_val [NeZero B] (x : G) : (high hp x).val = x.val / B := by
  obtain ⟨⟨j,r⟩,rfl⟩ := (words hp).surjective x
  rw [high,Equiv.symm_apply_apply,words_val,Nat.add_mul_div_left _ _ (NeZero.pos B),
    Nat.div_eq_of_lt r.isLt,zero_add]

noncomputable def weight (u : J → ℝ) (x : G) := u (high hp x)

theorem lift (F : G → ℝ) : (𝔼 x, F x) = 𝔼 j, 𝔼 r, F (words hp (j,r)) := by
  rw [← NativePad.avg_prod (fun x ↦ F (words hp x))]
  exact Fintype.expect_equiv (words hp).symm _ _ fun x ↦ by simp

theorem center [NeZero B] {u : J → ℝ} (hu : Centered u) : Centered (weight hp u) where
  zero := by
    rw [lift hp]
    simp only [weight,high,Equiv.symm_apply_apply,Finset.expect_const Finset.univ_nonempty]
    exact hu.zero
  bounded x := hu.bounded _

theorem increment (j : J) (r : L) (hr : r.val+1 < B) :
    1 + words hp (j,r) = words hp (j,⟨r.val+1,hr⟩) := by
  have hn := congrArg (fun n : ℕ ↦ (n:G)) (words_val hp j r)
  have ht := congrArg (fun n : ℕ ↦ (n:G)) (words_val hp j ⟨r.val+1,hr⟩)
  simp only [ZMod.natCast_zmod_val,Nat.cast_add,Nat.cast_one] at hn ht
  rw [hn,ht]
  abel

theorem step [NeZero N] [NeZero B] {u : J → ℝ} (hu : Centered u) :
    (𝔼 x : G, |weight hp u (1+x) - weight hp u x|) ≤ 2/(B:ℝ) := by
  let last : L := ⟨B-1,by have := NeZero.pos B; omega⟩
  rw [lift hp,← Finset.expect_const (Finset.univ_nonempty (α := J)) (2/(B:ℝ))]
  refine Finset.expect_le_expect fun j _ ↦ ?_
  have ht : (𝔼 r : L, if r = last then (2:ℝ) else 0) = 2/(B:ℝ) := by
    rw [Fintype.expect_eq_sum_div_card]
    simp
  rw [← ht]
  refine Finset.expect_le_expect fun r _ ↦ ?_
  split
  · exact (abs_sub _ _).trans ((add_le_add ((center hp hu).bounded _)
      ((center hp hu).bounded _)).trans (by norm_num))
  next h =>
    have hr : r.val+1 < B := by
      have : r.val ≠ B-1 := fun he ↦ h (Fin.ext he)
      omega
    rw [increment hp j r hr]
    simp [weight,high]

end

/-! ## Extending the one-step change to each possible error -/

section
variable {M : ℕ} [NeZero M]
local notation "G" => ZMod M

noncomputable def drift (f : G → ℝ) (e : G) := 𝔼 a, |f (e+a) - f a|

theorem drift_neg (f : G → ℝ) (e : G) : drift f (-e) = drift f e := by
  refine Fintype.expect_equiv (Equiv.addLeft (-e)) _ _ fun a ↦ ?_
  simp only [Equiv.coe_addLeft,add_neg_cancel_left,abs_sub_comm (f a)]

theorem drift_add (f : G → ℝ) (e b : G) : drift f (e+b) ≤ drift f e + drift f b := by
  have ht : drift f e = 𝔼 a, |f (e+(b+a)) - f (b+a)| := by
    symm
    exact Fintype.expect_equiv (Equiv.addLeft b) _ _ fun _ ↦ rfl
  rw [ht,drift,drift,← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun a _ ↦ by rw [add_assoc]; exact abs_sub_le _ _ _

theorem nat (f : G → ℝ) (n : ℕ) : drift f n ≤ (n:ℝ)*drift f 1 := by
  induction n with
  | zero => simp [drift]
  | succ n ih =>
    rw [Nat.cast_succ,Nat.cast_succ,add_mul,one_mul]
    exact (drift_add f _ _).trans (add_le_add ih le_rfl)

theorem shift (f : G → ℝ) (e : G) :
    drift f e ≤ ((LatticeCrypto.centeredRepr e).natAbs:ℝ) * drift f 1 := by
  let a := LatticeCrypto.centeredRepr e
  have he : (a:G) = e := by
    rw [show a = LatticeCrypto.centeredRepr e by rfl,
      LatticeCrypto.centeredRepr_eq_valMinAbs,ZMod.coe_valMinAbs]
  have hh := nat f a.natAbs
  change drift f e ≤ (a.natAbs:ℝ) * _
  have hn : ((a.natAbs:ℕ):G) = (|a|:ℤ) := by rw [← Int.natCast_natAbs]; simp
  rw [hn] at hh
  rcases le_total 0 a with ha|ha
  · rwa [abs_of_nonneg ha,he] at hh
  rwa [abs_of_nonpos ha,Int.cast_neg,he,drift_neg] at hh

end

section
variable (k z m : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "λ₀" => WideCenter.radius k
local notation "small" => (1/2:ℝ)^(WideCenter.depth k)

variable {H B' : ℕ} [NeZero H] [NeZero B'] (hp : modulus (FreeSet.index k) = H*B')
local notation "Weights" => Fin H → ℝ

theorem smooth (hb : 2*λ₀^2 ≤ B') {u : Weights} (hu : Centered u) :
    Smooth k (weight hp u) := by
  intro e he
  have hw : small = 1/(λ₀:ℝ) := by
    rw [div_pow,one_pow]
    unfold WideCenter.radius WideCenter.depth
    push_cast
    rfl
  have hr : 0 < (λ₀:ℝ) := by unfold WideCenter.radius; positivity
  have hB : 0 < (B':ℝ) := by exact_mod_cast NeZero.pos B'
  have ht := LevelPrefix.shift (weight hp u) e
  refine ht.trans ?_
  have hs : drift (weight hp u) 1 ≤ 2/(B':ℝ) := step hp hu
  have hd : 0 ≤ drift (weight hp u) 1 := Finset.expect_nonneg fun _ _ ↦ abs_nonneg _
  refine le_trans (mul_le_mul (Nat.cast_le.mpr he) hs hd hr.le) ?_
  rw [hw,← mul_div_assoc,div_le_div_iff₀ hB hr,one_mul]
  rw [mul_comm (λ₀:ℝ),mul_assoc,← sq]
  exact_mod_cast hb

end

end FormalProof4FHE.LWE.GSWOneCircular.LevelPrefix
