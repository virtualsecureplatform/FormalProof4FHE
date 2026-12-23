import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleMix

/-! # Direct endpoint bound for recovering the actual secret -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "W" => (2 : ZMod (modulus k)) ^ cutoff k


local notation "E" => allBits k
local notation "sig" => Triangle.signal (q := modulus k) 0
local notation "V" => Vertices k
local notation "Piv" => Edges k

local notation "I" => Fin (dimension k)
local notation "entry" => Orbit.scalar (allBits k)

local notation "J" => Triangle.Index (dimension k)


attribute [local instance] dim_ne
local notation "T" => direction k
local notation "nSq" => (dimension k * dimension k : ℕ)

variable (f : Guess k)
local notation "src" => Correction.source k

def shiftedGuess (z : Piv) := Correction.shifted k f (0,expand k z)

noncomputable def hitAt (x : Sample k) (z : Piv) :=
  reward k f x (0,adjusted k z x.1)

theorem hit_law (z : Piv) :
    wins k (shiftedGuess k f z) = expectation src (fun x ↦ hitAt k f x z) := by
  let g : ∀ j, Guess j := Function.update (fun _ _ _ ↦ false) k (shiftedGuess k f z)
  have he := Correction.diagonal g k
  simp only [g,Function.update_self] at he
  rw [he]
  apply congrArg (expectation _)
  funext x
  simp only [hitAt,shiftedGuess,reward,Correction.shifted,unpack,readView_storeTranscript,
    actual,adjusted,Pi.add_apply,add_assoc,Prod.mk_add_mk,add_zero]
  exact if_congr Iff.rfl rfl rfl

theorem peeled_hit (hk : 7 ≤ k) (z : Piv) {ε : ℝ}
    (h : ∀ w, expectation src (fun x ↦ Affine.response k f x w) ≤ ε) :
    expectation src (fun x ↦ hitAt k f x (project k (z - sig x.1))) ≤ ((N+1:ℕ):ℝ)*ε := by
  choose w hw using patch k hk
  let b := fun j ↦ w j + (0,expand k (project k z))
  let a := fun j ↦ (-(b j).1,(b j).2)
  let H := fun j x ↦ Affine.response k f x (a j)
  have hn (j) (x) : 0 ≤ H j x := by unfold H Affine.response reward; split <;> simp
  have hu (x : Sample k) : hitAt k f x (project k (z - sig x.1)) ≤ ∑ j, H j x := by
    obtain ⟨j,hj,_⟩ := layer_unique k hk x.1
    apply le_trans _ (Finset.single_le_sum (f := fun i ↦ H i x) (fun i _ ↦ hn i x)
      (Finset.mem_univ j))
    exact le_of_eq (by
      rw [hitAt,hw j x.1 hj]
      simp only [H,Affine.response,applyShift,a,b,phase,vecMul_neg,sub_eq_add_neg,add_comm])
  apply (Span.mono_E _ hu).trans
  unfold expectation
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simpa only [H,expectation,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
    using Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ h (a j))

noncomputable def recoveryAt (t : ℕ) :=
  expectation (path T t) (fun z ↦ wins k (shiftedGuess k f z))

theorem recovery_mix (hk : 7 ≤ k) (t L : ℕ) (hl : 0 < L)
    (ht : 16 * nSq * L^2 ≤ t) {ε : ℝ}
    (h : ∀ w, expectation src (fun x ↦ Affine.response k f x w) ≤ ε) :
    recoveryAt k f t ≤ (nSq:ℝ) * (4 / (L:ℝ)) + ((N+1:ℕ):ℝ)*ε := by
  let p := path T t
  let C := expectation p (fun z ↦ expectation src (fun x ↦ hitAt k f x (project k (z - sig x.1))))
  have hc : C ≤ ((N+1:ℕ):ℝ)*ε := by
    rw [← expectation_const p (((N+1:ℕ):ℝ)*ε)]
    exact Span.mono_E _ fun z ↦ peeled_hit k f hk z h
  refine le_trans (b := _ + C) ?_ (add_le_add le_rfl hc)
  apply sub_le_iff_le_add.mp
  apply (le_abs_self _).trans
  unfold recoveryAt C
  simp_rw [hit_law]
  rw [Public.swap,Public.swap p,← SquaredBias.expectation_sub]
  apply bounded
  intro x
  have hm := mix_function k hk t L hl ht x.1 (hitAt k f x) (by
    intro z; unfold hitAt reward; split <;> norm_num)
  rw [heat_project T _ (direction_project k),map_zero] at hm
  simp only [heat_law,zero_add,add_comm (-(sig x.1)),← sub_eq_add_neg] at hm
  exact hm

theorem recovery_zero : recoveryAt k f 0 = wins k f := by
  let g : ∀ j, Guess j := Function.update (fun _ _ _ ↦ false) k f
  have he := Correction.diagonal g k
  simp only [g,Function.update_self] at he
  rw [recoveryAt,path,expectation_pure,hit_law,he]
  simp only [hitAt,adjusted,Pi.add_apply,map_zero,add_zero,actual]

theorem recovery_nonneg (t : ℕ) : 0 ≤ recoveryAt k f t := by
  rw [← expectation_const (path T t) 0]
  apply Span.mono_E
  intro z
  rw [hit_law,← expectation_const src 0]
  apply Span.mono_E
  intro x
  unfold hitAt reward
  split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
