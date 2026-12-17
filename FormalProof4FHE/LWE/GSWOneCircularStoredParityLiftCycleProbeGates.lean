import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleProbeLocal

/-! # Circuits for products of fixed-guess agreement signs -/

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

def SignedCost (b : ℕ) (g : Batch k → ℝ) : Prop :=
  ∃ D' : View k → Bool, Builds (wires k) {D'} b ∧
    ∀ a, g a = if D' (save a) then (1:ℝ) else -1

theorem signed_mul {b c : ℕ} {g h : Batch k → ℝ} (hg : SignedCost k b g)
    (hh : SignedCost k c h) : SignedCost k (b+c+1) (fun a ↦ g a * h a) := by
  obtain ⟨u,hu,he⟩ := hg
  obtain ⟨v,hv,hd⟩ := hh
  refine ⟨_,Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.combine hu hv
    (fun i j ↦ decide (i=j)),?_⟩
  intro a
  simp only [he,hd]
  cases u (save a) <;> cases v (save a) <;> norm_num

theorem signed_prod {α : Type} (s : Finset α) (b : ℕ) (g : α → Batch k → ℝ)
    (h : ∀ j, SignedCost k b (g j)) :
    SignedCost k (s.card*(b+1)) (fun a ↦ ∏ j ∈ s, g j a) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ true,by simpa using Builds.constant (wires k) true,by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi,Finset.card_insert_of_notMem hi]
    rw [show (s.card+1)*(b+1) = b+s.card*(b+1)+1 by ring]
    exact signed_mul k (h i) ih

def TestBound (b : ℕ) (ε : ℝ) : Prop :=
  ∀ D' : View k → Bool, Builds (wires k) {D'} b →
    ∀ z, |advantageAt k (Leakage.bit k D') z| ≤ ε

theorem signed_adv {b : ℕ} {ε : ℝ} (h : TestBound k b ε)
    {g : Batch k → ℝ} (hg : SignedCost k b g) (z : Batch k) :
    |advantageAt k g z| ≤ 2*ε := by
  obtain ⟨D',hd,he⟩ := hg
  have hu (a : Batch k) : g a = 2 * Leakage.bit k D' a - 1 := by
    rw [he,Leakage.bit]
    split <;> norm_num
  have ht : advantageAt k g z = 2 * advantageAt k (Leakage.bit k D') z := by
    have hg' : g = fun a ↦ 2 * Leakage.bit k D' a - 1 := funext hu
    simp only [hg',advantageAt,mean,SquaredBias.expectation_sub,expectation_const_mul,
      expectation_const]
    ring
  rw [ht,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (h D' hd z) (by norm_num)

noncomputable def answer (a : Batch k) (t : Secret k) :=
  Feedback.step k plan f (save a) t

noncomputable def querySign (t : Secret k) (j : I) (a : Batch k) :=
  matchSign (answer k f plan a t j) (t j)

theorem query_signed (B' : Polynomial ℕ)
    (hf : ∀ j, Builds (wires k) {fun v ↦ f v j} (B'.eval k)) (t : Secret k) (j : I) :
    SignedCost k ((queryPoly B').eval k) (querySign k f plan t j) := by
  let z : Batch k := (Feedback.delta k plan t,0)
  have he := Correction.translate (native k) (publicSamples k)
    (show modulus k = 2^width k by unfold modulus; rfl) _ (hf j) z
  rw [query_eval]
  refine ⟨_,Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.combine he
    (Builds.constant (wires k) (t j)) (fun a b ↦ decide (a=b)),?_⟩
  rintro ⟨a,b⟩
  simp [querySign,answer,Feedback.step,Feedback.query,matchSign,z,
    unpack,readView_storeTranscript,Prod.mk_add_mk]

variable (d : ℕ)

noncomputable def monomialSign (t : Secret k) (p : Fin d → I) (a : Batch k) :=
  ∏ j, querySign k f plan t (p j) a

theorem monomial_signed (B' : Polynomial ℕ)
    (hf : ∀ j, Builds (wires k) {fun v ↦ f v j} (B'.eval k)) (t : Secret k) (p : Fin d → I) :
    SignedCost k (d*((queryPoly B').eval k+1)) (monomialSign k f plan d t p) := by
  unfold monomialSign
  simpa only [Finset.card_univ,Fintype.card_fin] using signed_prod k Finset.univ _
    (fun i ↦ querySign k f plan t (p i)) (fun i ↦ query_signed k f plan B' hf t (p i))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
