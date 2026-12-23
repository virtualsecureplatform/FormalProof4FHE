import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleProbeResidual

/-! # Isolating a dense Walsh character on the ordinary LWE input -/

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

open IntervalCover.Circuit IntervalCover.Circuit.Gates.Validation
open IntervalCover.Circuit.Gates.Decode
variable (D : ViewObserver k)

local notation "μ" => path (direction k) (duration.eval k)
variable (i : Fin (dimension k)) (idx : ∀ j, Fin (dimension j)) (O : ∀ j, ViewObserver j)
    (hl : Hard dimension) (B : Polynomial ℕ) (ho : Small O B)

variable (m : ℕ)
local notation "Arr" => Fin m → Edges k
local notation "ν" => ProbComp.sampleIID m μ

variable (r : ℕ)
local notation "X" => Sample k
local notation "Y" => Edges k
local notation "𝒯" => target k
local notation "LeftFn" => Sample k → Edges k → Fin r → ℝ
local notation "RightFn" => Edges k → Fin r → ℝ

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (f : Guess k) (S : Finset (Fin (dimension k)))


open Affine.Digits
local notation "src" => Correction.source k
local notation "blind" => ($ᵗ Secret k)
variable (plan : Feedback.Plan k)

def chosenBits : Secret k := fun i ↦ decide (i ∈ S)

theorem wave_count (s : Secret k) :
    wave k S s = (-1:ℝ) ^ (Overlap.count s (chosenBits k S)).val := by
  have he : Finset.univ.filter (fun i ↦ i ∈ S) = S := by ext; simp
  simp only [Overlap.count,Query.overlap,← Finset.prod_pow_eq_pow_sum,wave]
  conv_lhs => rw [← he,Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S <;> cases hs : s i <;> simp [chosenBits,hi,matchSign]

theorem holds_count (hk : 7 ≤ k) (u s : Secret k) (j : Fin (N+1)) :
    Holds k [Slice.overlap k u j] s ↔ Overlap.count s u = j := by
  simp only [Holds,List.mem_singleton,forall_eq,Slice.value,Slice.overlap,Query.inner,sub_eq_zero]
  change ((Overlap.count s u).val : R) = j.val ↔ _
  have hq : N < modulus k :=
    (Overlap.room k hk).trans_le (by
      simp only [modulus,cutoff]
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  have hl (i : Fin (N+1)) : i.val < modulus k := by omega
  refine ⟨fun h ↦ ?_,fun h ↦ by rw [h]⟩
  have ht := congrArg ZMod.val h
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (hl _),Nat.mod_eq_of_lt (hl _)] at ht
  exact Fin.ext ht

theorem weighted_response (w : Secret k → ℝ) :
    probeGap k (fun s a ↦ w s * readout k D a) =
      expectation blind (fun s ↦ w s * Slice.response k (readout k D) 0 s 0) := by
  rw [probe_gap_law]
  simp only [source,Pair.instanceDraw,Span.bind_E,expectation_pure]
  rw [← SquaredBias.expectation_sub]
  congr 1
  funext s
  simp [Slice.response,Slice.phase,Leakage.centered,atSecret,mean,expectation_const_mul,mul_sub]
  rw [Public.swap]
  exact Or.inl rfl

def WeightBound (b : ℕ) (ε : ℝ) : Prop :=
  ∀ O' : ViewObserver k, Mixture (wires k) O' b →
    ∀ L, (∀ a ∈ L, Slice.Admissible k a) → ∀ z, |Slice.part k O' 0 L z| ≤ ε

theorem wave_gap (hk : 7 ≤ k) {b : ℕ} {ε : ℝ} (hb : WeightBound k b ε)
    (hd : Mixture (wires k) D b) :
    |probeGap k (fun s a ↦ wave k S s * readout k D a)| ≤ ((N:ℝ)+1)*ε := by
  let u := chosenBits k S
  have he : probeGap k (fun s a ↦ wave k S s * readout k D a) =
      ∑ j : Fin (N+1), (-1:ℝ)^j.val * Slice.part k D 0 [Slice.overlap k u j] 0 := by
    rw [weighted_response]
    simp only [Slice.part,← expectation_const_mul,← sum_expect]
    congr 1
    funext s
    simp [holds_count k hk,mul_ite,wave_count,u]
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hj (j : Fin (N+1)) := hb D hd [Slice.overlap k u j]
    (by simp [admissible_overlap k hk]) 0
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hj j)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
