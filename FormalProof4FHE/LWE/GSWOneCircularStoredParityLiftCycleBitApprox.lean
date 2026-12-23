import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleBitLinear

/-! # Factoring the sampled error signs up to mean absolute error -/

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


noncomputable def signAt (z : Arr) (x : X) (a b : Fin m) (j : I) :=
  matchSign (shiftedGuess k f (z b - z a) (save x.2) j) (x.1 j)

def ApproxBit (z : Arr) (ε : ℝ) (j : I) : Prop :=
  ∃ (u : X → Fin m → Fin r → ℝ) (v : Fin m → Fin r → ℝ),
    (∀ x a b, |u x a ⬝ᵥ v b| ≤ 1) ∧
    ∀ a b, (expectation 𝒯 fun x ↦ |signAt k m f z x a b j - u x a ⬝ᵥ v b|) ≤ ε

theorem approx_product (z : Arr) (ε : ℝ) (hr : r^S.card < m)
    (h : ∀ j ∈ S, ApproxBit k m r f z ε j) :
    Predictable k m f S (m * (S.card * ε)) z := by
  choose u v hu hv using fun j : ↥S ↦ h j.val j.property
  let L := ↥S → Fin r
  let left := fun (x : X) (a : Fin m) (p : L) ↦ ∏ j, u j x a (p j)
  let right := fun (b : Fin m) (p : L) ↦ ∏ j, v j b (p j)
  refine predict_linear k m f S z _ left right (by simpa [L] using hr) ?_
  intro a b
  let e := fun (x : X) (j : ↥S) ↦ |signAt k m f z x a b j.val - u j x a ⬝ᵥ v j b|
  have he (x : X) :
      |response k m f S z x a b - left x a ⬝ᵥ right b| ≤ ∑ j, e x j := by
    have ha : response k m f S z x a b = ∏ j : ↥S, signAt k m f z x a b j.val :=
      (Finset.prod_attach S (signAt k m f z x a b)).symm
    have hb : left x a ⬝ᵥ right b = ∏ j, u j x a ⬝ᵥ v j b := by
      simp only [dotProduct,left,right,← Finset.prod_mul_distrib]
      rw [Fintype.prod_sum (fun j t ↦ u j x a t * v j b t)]
    rw [ha,hb]
    refine prod_error _ _ _ ?_ (fun j ↦ hu j x a b)
    intro j
    unfold signAt matchSign
    split <;> norm_num
  apply (Span.mono_E 𝒯 he).trans
  rw [sum_expect]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,e] using
    Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hv j a b)

variable (d : ℕ)

def ApproxArray (z : Arr) : Prop :=
  ∃ (s : Finset I) (ε : ℝ), 2*k ≤ s.card ∧ 0 ≤ ε ∧
    (m:ℝ) * (((d+d:ℕ):ℝ) * ε) ≤ tolerance k d ∧
    ∀ j ∈ s, ApproxBit k m r f z ε j

theorem approx_rebuild (z : Arr) (hm : (r+1)^(d+d) < m) (h : ApproxArray k m r f d z) :
    Rebuild k m f d z := by
  obtain ⟨s,ε,hs,hp,he,hj⟩ := h
  refine ⟨s,hs,?_⟩
  intro a ha _ hd
  have hr : r^a.card < m := lt_of_le_of_lt ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) hd)) hm
  obtain ⟨i,c,hc,hn,ht⟩ := approx_product k m r f a z ε hr (fun j h ↦ hj j (ha h))
  exact ⟨i,c,hc,hn,ht.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) hp) (Nat.cast_nonneg _)).trans he)⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
