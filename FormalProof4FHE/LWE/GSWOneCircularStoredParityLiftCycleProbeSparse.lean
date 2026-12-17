import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleProbeUniform

/-! # Polynomial lists of unrestricted secret parities -/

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

variable (A : Menu k)

theorem capture_sparse (d : ℕ) :
    ∃ (m' : ℕ) (freq : Fin m' → Finset (Fin (dimension k))),
      m' ≤ A.card^d ∧ Function.Injective freq ∧
      Captures k m' f plan (kernelTerm k m' freq) d (hitModel k f plan A) := by
  let C := iterMenu k A d
  let e : Fin C.card ≃ ↥C := Fintype.equivOfCardEq (by simp)
  let freq := fun i ↦ (e i).val
  have hi : Function.Injective freq := fun _ _ h ↦ e.injective (Subtype.ext h)
  have hu (a : Finset I) (h : a ∈ C) : ∃ i, freq i = a :=
    ⟨e.symm ⟨a,h⟩,by simp [freq]⟩
  refine ⟨C.card,freq,iter_size _ _ _,hi,?_⟩
  intro x hx
  obtain ⟨h,hs⟩ := hx
  have he : applyProbe k C.card (kernelTerm k C.card freq) (probePower k f plan d x.2) =
      probePower k f plan d x.2 :=
    support_fix k _ C freq hi hu (support_pow _ _ hs d)
  have hm : probePower k f plan d x.2 x.1 = (N:ℝ)^d := by
    simp [probePower,h,overlap,matchSign]
  rw [probeValue,he,hm]
  nlinarith [sq_nonneg ((N:ℝ)^d)]

variable (F : ∀ j, Guess j) (hf : ∀ j i, Builds (wires j) {fun v ↦ F j v i} (B.eval j))
    (plans : ∀ j, Feedback.Plan j) (menus : ∀ j, Menu j)

def Sparse : Prop :=
  ∃ P : Polynomial ℕ, ∀ j, (menus j).card ≤ P.eval j

theorem sparse_filtered (h : Sparse menus) :
    DenseFiltered F plans (fun j ↦ hitModel j (F j) (plans j) (menus j)) := by
  obtain ⟨P,hp⟩ := h
  intro d
  refine ⟨P^d,?_⟩
  intro j
  obtain ⟨m',freq,hs,hi,ht⟩ := capture_sparse j (F j) (plans j) (menus j) d
  rw [Polynomial.eval_pow]
  exact ⟨m',freq,hs.trans (Nat.pow_le_pow_left (hp j) d),hi,ht⟩

include hl hf in
theorem sparse_secure (h : Sparse menus) :
    negligible (fun j ↦ ENNReal.ofReal
      (portion j (hitModel j (F j) (plans j) (menus j)))) :=
  dense_secure hl B F hf plans _ (sparse_filtered F plans menus h)

include hl hf in
theorem sparse_fitted (h : Sparse menus) :
    negligible (fun j ↦ ENNReal.ofReal
      (expectation (source j) (fittedHit j (F j) (plans j) (menus j)))) := by
  simp_rw [fitted_translate]
  exact sparse_secure hl B F hf plans menus h

variable (laws : ∀ j, ProbComp (Feedback.Plan j))

include hl hf in
theorem sparse_average (h : Sparse menus) :
    negligible (fun j ↦ ENNReal.ofReal (expectation (source j) fun x ↦
      reward j (F j) x (actual j x) * planMass j (F j) (menus j) (laws j) x)) := by
  choose q _ hq using fun j ↦ Finset.exists_max_image Finset.univ
    (fun q ↦ expectation (source j) (fittedHit j (F j) q (menus j))) Finset.univ_nonempty
  refine negligible_of_le ?_ (sparse_fitted hl B F hf q menus h)
  intro j
  apply ENNReal.ofReal_le_ofReal
  simp_rw [plan_mass_eq]
  rw [Public.swap]
  conv_rhs => rw [← expectation_const (laws j) (expectation _ _)]
  exact Span.mono_E _ fun p ↦ hq j p (Finset.mem_univ _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
