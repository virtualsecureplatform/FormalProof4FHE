import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleBitRobust

/-! # Signed moments from parity bounds -/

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


variable (p : ProbComp (Sample k))

noncomputable def margin (x : X) := ∑ j : I, errChar k f {j} x

noncomputable def mixedMoment (l : ℕ) :=
  expectation p (fun x ↦ margin k f x ^ l * errChar k f S x)

theorem moment_succ (l : ℕ) :
    mixedMoment k f S p (l+1) =
      ∑ j : I, mixedMoment k f (oddSet k {j} S) p l := by
  unfold mixedMoment
  rw [← sum_expect p (fun x j ↦ margin k f x ^ l * errChar k f (oddSet k {j} S) x)]
  apply congrArg (expectation _)
  funext x
  rw [pow_succ]
  simp only [margin,Finset.mul_sum,Finset.sum_mul,mul_assoc,cross_law]

theorem card_toggle (j : I) :
    (if j ∈ S then (oddSet k {j} S).card + 1 = S.card
      else (oddSet k {j} S).card = S.card + 1) := by
  by_cases h : j ∈ S
  · rw [ite_eq_left h,show oddSet k {j} S = S.erase j by
      ext i
      by_cases hi : i = j <;> simp [oddSet,hi,h]]
    exact Finset.card_erase_add_one h
  rw [ite_eq_right h,show oddSet k {j} S = insert j S by
    ext i
    by_cases hi : i = j <;> simp [oddSet,hi,h]]
  exact Finset.card_insert_of_notMem h

theorem toggle_sum (D' : ℕ) (hd : S.card ≤ D') (L : ℝ) (hl' : 1 ≤ L)
    (he : (N:ℝ) = L^2) :
    (∑ j : I, if j ∈ S then L else 1/L) ≤ (D'+1:ℝ) * L := by
  have ht (j : I) : (if j ∈ S then L else 1/L) ≤ (if j ∈ S then L else 0) + 1/L := by
    split <;> linarith [show 0 ≤ 1/L by positivity]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ ht j)).trans
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,
    Finset.card_univ,Fintype.card_fin,he,show L^2*(1/L) = L by field_simp,add_mul,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (by positivity)) le_rfl

theorem toggle_ratio (j : I) (L : ℝ) (hl' : 1 ≤ L) :
    L^S.card = L^(oddSet k {j} S).card * (if j ∈ S then L else 1/L) := by
  have he := card_toggle k S j
  split at he
  next h => rw [ite_eq_left h,← he,pow_succ]
  next h => rw [ite_eq_right h,he,pow_succ]; field_simp

def SmallParity (l : ℕ) (ε : ℝ) :=
  ∀ a : Finset I, a.Nonempty → a.card ≤ l → |expectation p (errChar k f a)| ≤ ε

theorem moment_bound (d : ℕ) (ε L : ℝ) (hp : 0 ≤ ε) (hl' : 1 ≤ L)
    (he : (N:ℝ) = L^2) (hq : SmallParity k f p d ε) (l : ℕ) (hd : S.card+l ≤ d) :
    |mixedMoment k f S p l| * L^S.card ≤
      (((d:ℝ)+1)*L)^l + (N:ℝ)^l * ε * L^S.card := by
  induction l generalizing S with
  | zero =>
    rw [pow_zero,pow_zero,one_mul]
    by_cases h : S.Nonempty
    · have hu := mul_le_mul_of_nonneg_right (hq S h (by omega))
        (by positivity : 0 ≤ L^S.card)
      simp only [mixedMoment,pow_zero,one_mul]
      exact hu.trans (le_add_of_nonneg_left zero_le_one)
    rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp [mixedMoment,errChar,expectation_const,hp]
  | succ l ih =>
    let g := fun j : I ↦ if j ∈ S then L else 1/L
    let c := (((d:ℝ)+1)*L)^l
    let t := (N:ℝ)^l * ε * L^S.card
    have hu (j : I) : |mixedMoment k f (oddSet k {j} S) p l| * L^S.card ≤ c * g j + t := by
      have hx := odd_size k {j} S
      rw [Finset.card_singleton] at hx
      have hg : 0 ≤ g j := by unfold g; split <;> positivity
      have ht := mul_le_mul_of_nonneg_right (ih (oddSet k {j} S) (by omega)) hg
      rw [add_mul,mul_assoc _ (L^_),mul_assoc _ (L^_)] at ht
      have hy : L^(oddSet k {j} S).card * g j = L^S.card := (toggle_ratio k S j L hl').symm
      rwa [hy] at ht
    rw [moment_succ]
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun j _ ↦ hu j).trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,pow_succ,pow_succ]
    refine add_le_add (mul_le_mul_of_nonneg_left
      (toggle_sum k S d (by omega) L hl' he) (by unfold c; positivity)) ?_
    unfold t
    exact le_of_eq (by ring)

theorem even_moment (d : ℕ) (ε : ℝ) (hp : 0 ≤ ε)
    (hq : SmallParity k f p (2*d) ε) :
    (expectation p fun x ↦ (margin k f x ^ 2)^d) ≤
      (((2*(d:ℝ)+1)^2)*(N:ℝ))^d + (N:ℝ)^(2*d) * ε := by
  let L := Real.sqrt N
  have h1 : 1 ≤ L := Real.one_le_sqrt.mpr (by exact_mod_cast NeZero.pos N)
  have hl' : (N:ℝ) = L^2 := (Real.sq_sqrt (by positivity : (0:ℝ) ≤ N)).symm
  have hu := moment_bound k f ∅ p _ ε L hp h1 hl' hq (2*d) (by simp)
  simp only [mixedMoment,errChar,Finset.prod_empty,mul_one,Finset.card_empty,pow_zero,
    Nat.cast_mul 2 d,Nat.cast_ofNat,pow_mul,mul_pow,← hl'] at hu
  simp only [mul_pow,pow_mul,show N = binaryDimension k by change binaryDimension k * 1 = _; rw [mul_one]]
  exact (le_abs_self _).trans hu

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
