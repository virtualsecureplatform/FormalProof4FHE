import FormalProof4FHE.LWE.GSWOneCircularStoredParityPublicStep

/-! # A fixed ordinary public LWE message bit given the remaining stored key -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.PublicBit
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval translated)
open LatticeCrypto TFHE.NoiseBounds Rigidity
open scoped Classical

variable (k : ℕ) (D : ViewObserver k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)

def bit : Body k := Pi.single (Swap.first k) (↑(modulus k / 2 : ℕ) : R)

def change (v : View k) : View k :=
  storeTranscript (native k) (unpack (native k) (publicSamples k) v + (0,bit k))

def changed : ViewObserver k := D ∘ change k

noncomputable def gap :=
  (K >>= D).boolDistAdvantage (K >>= changed k D)

def Secure : Prop :=
  ∀ (B : Polynomial ℕ) (O : ∀ j, ViewObserver j), Small O B →
    negligible (fun j ↦ ENNReal.ofReal (gap j (O j)))

theorem invariant :
    evalDist (U >>= changed k D) = evalDist (U >>= D) := by
  simp only [ideal,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind,
    changed,change,unpack,readView_storeTranscript]
  exact evalDist_bind_bijective_uniform_cross _ (AddGroup.addRight_bijective
    ((0,bit k) : Batch k)) (fun x ↦ D (storeTranscript (native k) x))

theorem of_pseudorandom (hp : Pseudorandom) : Secure := by
  intro B O ho
  let T := fun j ↦ changed j (O j)
  have ht : Small T (queryPoly B) := by
    intro j
    rw [query_eval]
    obtain ⟨I,inst,p,f,hn,hs,hf,he⟩ := translated (native j) (publicSamples j)
      (show modulus j = 2^width j by unfold modulus; rfl) (ho j) (0,bit j)
    exact ⟨I,inst,p,f,hn,hs,fun i ↦ (hf i).budget (Nat.le_succ _),he⟩
  refine negligible_of_le ?_ (negligible_ofReal_add (hp _ _ ho) (hp _ _ ht))
  intro j
  apply ENNReal.ofReal_le_ofReal
  unfold gap uniformGap ProbComp.boolDistAdvantage T
  rw [probOutput_congr rfl (invariant j (O j)),
    abs_sub_comm (Pr[= true | real (native j) (dimension j) (publicSamples j)
      (fresh j) >>= changed j (O j)].toReal)]
  exact abs_sub_le _ _ _

theorem far (hk : 2 ≤ k) :
    wideRadius k + wideRadius k < (centeredRepr (bit k (Swap.first k))).natAbs := by
  have hq : 8 * wideRadius k ≤ modulus k := by
    rw [← radius_eq k (by omega)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 3 ≤ scale k by unfold scale; omega))
  have hr : 0 < wideRadius k := by unfold wideRadius GSWOneCircular.weight radius; positivity
  have hp : 0 < modulus k := by omega
  rw [bit,Pi.single_eq_same,centeredRepr_eq_valMinAbs,ZMod.valMinAbs_def_pos,
    ZMod.val_natCast,Nat.mod_eq_of_lt (show modulus k / 2 < modulus k by omega)]
  split <;> omega

def offset (s : Secret k) := StoredParity.signal (native k) (publicSamples k) s + bit k

def altered (x : Sample k) : Sample k := (x.1,x.2 + (0,offset k x.1))

theorem invalid (hk : 2 ≤ k) (x : Sample k) (hx : x ∈ support (source k)) :
    ¬ nativeValid k (altered k x) := by
  intro h
  have hu := h (Swap.first k)
  have hv := valid_source k x hx (Swap.first k)
  have hb := (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add hu hv)
  simp only [altered,offset,actual,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    sub_zero,add_zero,Pi.sub_apply,Pi.add_apply,sub_sub_sub_cancel_right] at hb
  have he (a b c : R) : a + (b+c) - b - a = c := by abel
  rw [he] at hb
  exact (far k hk).not_ge hb

theorem law :
    evalDist (K >>= changed k D) =
      evalDist (source k >>= fun x ↦ D (Public.display k (altered k x))) := by
  rw [evalDist_bind,Public.operational,← evalDist_bind]
  simp only [target,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind,
    Public.display,changed,change,unpack,readView_storeTranscript,altered,offset,actual,
    add_assoc,Prod.mk_add_mk,add_zero]

variable (F : ∀ j, Guess j)
local notation "V" => verifier (fun j x ↦ pure (F j x)) k

theorem false_positive (hk : 2 ≤ k) :
    Pr[= true | K >>= changed k V].toReal ≤ (1/2:ℝ)^k := by
  rw [probOutput_congr rfl (law k V),PartialSearch.event]
  refine le_trans ?_ (Public.wrong_mean k hk (offset k))
  unfold expectation
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx : x ∈ support (source k)
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    let y := altered k x
    let t := F k (Public.display k y)
    change Pr[= true | V (Public.display k y)].toReal ≤ Public.wrong k y
    have h : V (Public.display k y) =
        pure (check (native k) (publicSamples k) (wideRadius k) y.2 t) := by
      simp only [verifier,validate,Public.display,readView_storeTranscript,map_pure,t]
    rw [h,output]
    split
    · rename_i ht
      exact Public.paid k y ⟨t,ht⟩ (invalid k hk x hx)
    exact Public.wrong_nonneg _ _
  simp [probOutput_eq_zero_of_not_mem_support hx]

theorem recovery (hk : 2 ≤ k) :
    wins k (F k) ≤ gap k V + (1/2:ℝ)^k := by
  have hw : wins k (F k) ≤ Pr[= true | K >>= V].toReal :=
    StoredParity.real_le (fresh k) (native k) (publicSamples k) (wideRadius k)
      (fun x ↦ pure (F k x)) (fresh_bound k)
  unfold gap ProbComp.boolDistAdvantage
  refine hw.trans ?_
  exact (sub_le_iff_le_add.mp (le_abs_self _)).trans (add_le_add le_rfl (false_positive k F hk))

theorem oneWay (h : Secure) : OneWay := by
  intro B A ha
  have hv := h _ _ (verification B A ha)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hv
    DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [Filter.eventually_ge_atTop 2] with j hj
  exact ENNReal.ofReal_le_ofReal (recovery j A hj)

theorem pseudorandom_iff : Pseudorandom ↔ Secure :=
  ⟨of_pseudorandom,fun h ↦ pseudorandom_of_oneWay (oneWay h)⟩

theorem circular_iff (hl : Hard dimension) : Circular ↔ Secure :=
  (circular_iff_oneWay hl).trans (pseudorandom_iff_oneWay.symm.trans pseudorandom_iff)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.PublicBit
