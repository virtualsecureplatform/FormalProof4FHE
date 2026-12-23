import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleBitSpectrum

/-! # A polynomial array of shifted answers on one publicly verified key -/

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


variable (g : Guess k)

def NearPair (v : View k) (z : Arr) :=
  ∃ a b : Fin m, a ≠ b ∧ Similar k f g v (z b - z a)

noncomputable def nearMass :=
  expectation K fun v ↦ expectation ν fun z ↦ if NearPair k m f g v z then (1:ℝ) else 0

noncomputable def charge (v : View k) (z : Arr) (ij : Fin m × Fin m) :=
  if ij.1 = ij.2 then (0:ℝ) else agreeCredit k f g v (z ij.2 - z ij.1)

theorem return_nonneg : 0 ≤ returnMass k f g := by
  unfold returnMass pairMean expectation
  iterate 3
    refine Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
  simp only [agreeCredit]
  split <;> norm_num

theorem charge_bound (ij : Fin m × Fin m) :
    (expectation K fun v ↦ expectation ν fun z ↦ charge k m f g v z ij) ≤
      returnMass k f g := by
  rw [Public.swap]
  by_cases h : ij.1 = ij.2
  · simp only [charge,h,ite_true,expectation_const]
    exact return_nonneg _ _ _
  simp only [charge,ite_eq_right h]
  exact (two_paths k m _ _ h (fun a b ↦ expectation K fun v ↦ agreeCredit k f g v (b-a))).le

theorem near_bound : nearMass k m f g ≤ ((m*m:ℕ):ℝ) * returnMass k f g := by
  have he (v : View k) (z : Arr) :
      (if NearPair k m f g v z then (1:ℝ) else 0) ≤ ∑ ij, charge k m f g v z ij := by
    have hn (ij : Fin m × Fin m) : 0 ≤ charge k m f g v z ij := by
      unfold charge agreeCredit
      split_ifs <;> norm_num
    split
    next h =>
      obtain ⟨a,b,hab,h⟩ := h
      apply le_trans _ (Finset.single_le_sum (fun ij _ ↦ hn ij) (Finset.mem_univ (a,b)))
      simp [charge,hab,agreeCredit,h]
    exact Finset.sum_nonneg fun _ _ ↦ hn _
  apply le_trans (Span.mono_E K fun v ↦ Span.mono_E ν fun z ↦ he v z)
  simp_rw [sum_expect]
  simpa only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_prod,Fintype.card_fin]
    using Finset.sum_le_sum (s := Finset.univ) (fun ij _ ↦ charge_bound k m f g ij)

variable (F G : ∀ j, Guess j) (hg : ∀ j i, Builds (wires j) {fun v ↦ G j v i} (B.eval j))

include hl hg in
theorem near_secure (P : Polynomial ℕ) :
    negligible (fun j ↦ ENNReal.ofReal (nearMass j (P.eval j) (F j) (G j))) := by
  refine negligible_of_le ?_ (scaled (P*P) (return_secure hl B F G hg))
  intro j
  rw [Polynomial.eval_mul]
  exact ENNReal.ofReal_le_ofReal (near_bound _ _ _ _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
