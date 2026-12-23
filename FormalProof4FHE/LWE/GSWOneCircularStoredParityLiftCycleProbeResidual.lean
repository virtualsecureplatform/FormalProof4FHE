import FormalProof4FHE.LWE.GSWOneCircularStoredParityBinarySearch
import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleProbeJoint

/-! # One residual shared by the fresh circular game and binary kernel search -/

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

variable (F G : ∀ j, Guess j) (hf : ∀ j i, Builds (wires j) {fun v ↦ F j v i} (B.eval j))
    (C : Polynomial ℕ) (hg : ∀ j i, Builds (wires j) {fun v ↦ G j v i} (C.eval j))
    (P R' L H : Polynomial ℕ) (menus : ∀ j, Menu j)
    (laws : ∀ j, ProbComp (Feedback.Plan j))

noncomputable def surviving (j : ℕ) :=
  portion j (Survives j (P.eval j+1) (F j) (G j) (R'.eval j) (L.eval j+1)
    (H.eval j+1) (menus j) (laws j))

include hl hf hg in
theorem surviving_iff (h : Admissible menus) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) ↔
    negligible (fun j ↦ ENNReal.ofReal (surviving F G P R' L H menus laws j)) := by
  constructor
  · intro hu
    exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal
      (joint_bounds j _ _ _ _ _ _ _ _).1) hu
  intro hu
  refine negligible_of_le ?_ (negligible_ofReal_add hu
    (negligible_ofReal_add (covered_secure hl B F hf R')
      (negligible_ofReal_add (scaled (L+1) (exception_secure hl B F G hf C hg P))
        (scaled (H+1) (average_secure_model hl B F hf menus laws h)))))
  intro j
  simp only [Polynomial.eval_add,Polynomial.eval_one]
  exact ENNReal.ofReal_le_ofReal (joint_bounds j _ _ _ _ _ _ _ _).2

def Remaining : Prop :=
  ∀ (b' : Polynomial ℕ) (f' : ∀ j, Guess j),
    (∀ j i, Builds (wires j) {fun v ↦ f' j v i} (b'.eval j)) →
    ∃ (c' : Polynomial ℕ) (g' : ∀ j, Guess j) (p r' l h : Polynomial ℕ)
      (a : ∀ j, Menu j) (q : ∀ j, ProbComp (Feedback.Plan j)),
      (∀ j i, Builds (wires j) {fun v ↦ g' j v i} (c'.eval j)) ∧
      Admissible a ∧ negligible (fun j ↦ ENNReal.ofReal (surviving f' g' p r' l h a q j))

include hl in
theorem oneWay_iff_remaining : OneWay ↔ Remaining := by
  constructor
  · intro h b' f' hf'
    let q := fun j ↦ (pure (fun _ ↦ false) : ProbComp (Feedback.Plan j))
    exact ⟨b',f',1,1,1,1,fun j ↦ shortMenu j 1,q,hf',short_admissible 1,
      (surviving_iff hl b' f' f' hf' b' hf' 1 1 1 1 _ q (short_admissible 1)).mp
        (h b' f' hf')⟩
  intro h b' f' hf'
  obtain ⟨c',g',p,r',l,u,a,q,hg',ha,he⟩ := h b' f' hf'
  exact (surviving_iff hl b' f' g' hf' c' hg' p r' l u a q ha).mpr he

include hl in
theorem circular_iff_remaining : Circular ↔ Remaining :=
  (circular_iff_oneWay hl).trans (oneWay_iff_remaining hl)

include hl in
theorem binary_iff_remaining : BinarySearch.Secure ↔ Remaining :=
  BinarySearch.oneWay_iff.symm.trans (oneWay_iff_remaining hl)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
