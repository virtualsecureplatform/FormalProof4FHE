import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleProbeGates

/-! # Transfer of the squared response at the hidden secret -/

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

variable (w : Fin m → Secret k → Secret k → ℝ) (d l : ℕ)

noncomputable def applyProbe (h : Secret k → ℝ) (s : Secret k) :=
  expectation blind fun t ↦ (∑ i, w i t s) * h t

noncomputable def probePower (a : Batch k) (t : Secret k) :=
  (overlap k (answer k f plan a t) t)^d

noncomputable def probeValue (s : Secret k) (a : Batch k) :=
  applyProbe k m w (probePower k f plan d a) s

local notation "Idx" => Fin m × (Fin d → Fin (dimension k))

noncomputable def termAt (t : Secret k) (q : Idx) (s : Secret k) (a : Batch k) :=
  w q.1 t s * monomialSign k f plan d t q.2 a

theorem expansion (s : Secret k) (a : Batch k) :
    probeValue k m f plan w d s a =
      expectation blind (fun t ↦ ∑ q : Idx, termAt k m f plan w d t q s a) := by
  unfold probeValue applyProbe
  apply congrArg (expectation _)
  funext t
  rw [probePower,overlap,Fintype.sum_pow,Fintype.sum_prod_type,Finset.sum_mul]
  simp only [Finset.mul_sum,termAt,monomialSign,querySign]

theorem square_avg {α : Type} [Fintype α] (p : ProbComp α) (h : α → ℝ) :
    (expectation p h)^2 = expectation p (fun t ↦ expectation p fun u ↦ h t * h u) := by
  simp only [expectation_const_mul]
  rw [sq]
  conv_rhs => enter [2,t]; rw [mul_comm]
  rw [expectation_const_mul]

theorem square_expansion (s : Secret k) (a : Batch k) :
    (probeValue k m f plan w d s a)^2 =
      expectation blind fun t ↦ expectation blind fun u ↦
        ∑ q : Idx, ∑ r' : Idx, termAt k m f plan w d t q s a * termAt k m f plan w d u r' s a := by
  rw [expansion,square_avg]
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply congrArg (expectation _)
  funext t
  apply congrArg (expectation _)
  funext u
  rw [Finset.sum_comm]

def squareSize (b : ℕ) := d*(b+1) + d*(b+1) + 1

variable (hf : ∀ j, Builds (wires k) {fun v ↦ f v j} (B.eval k))
  (hw : ∀ i t, LocalSign k (w i t) l)
  {ε : ℝ} (hp : 0 ≤ ε) (hb : TestBound k (squareSize d ((queryPoly B).eval k)) ε)

include hf hw hp hb in
theorem term_gap (t u : Secret k) (q r' : Idx) :
    |probeGap k (fun s a ↦ termAt k m f plan w d t q s a * termAt k m f plan w d u r' s a)| ≤
      2^(l+l) * (2*ε) := by
  have ht := signed_mul k (monomial_signed k f plan d B hf t q.2)
    (monomial_signed k f plan d B hf u r'.2)
  have he := local_probe k _ _ (local_mul k _ _ _ (hw q.1 t) (hw r'.1 u)) _
    (by positivity : 0 ≤ 2*ε) (signed_adv k hb ht)
  apply le_trans _ he
  apply le_of_eq
  congr 2
  funext s a
  unfold termAt
  ring

include hf hw hp hb in
theorem square_gap :
    |probeGap k (fun s a ↦ (probeValue k m f plan w d s a)^2)| ≤
      ((m*N^d:ℕ):ℝ) * (((m*N^d:ℕ):ℝ) * (2^(l+l) * (2*ε))) := by
  simp_rw [square_expansion,probe_avg]
  apply bounded
  intro t
  apply bounded
  intro u
  simp_rw [probe_sum]
  have hc : Fintype.card (Idx) = m*N^d := by simp
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hu (q : Idx) := (Finset.abs_sum_le_sum_abs
    (fun r' : Idx ↦ probeGap k (fun s a ↦ termAt k m f plan w d t q s a *
      termAt k m f plan w d u r' s a)) Finset.univ).trans
        (Finset.sum_le_sum fun r' _ ↦ term_gap k B m f plan w d l hf hw hp hb t u q r')
  simpa only [Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun q _ ↦ hu q)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
