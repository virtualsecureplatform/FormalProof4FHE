import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleProbePlans

/-! # Remaining successes after testing all selected plans and times -/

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

def OrbitRemaining : Prop :=
  ∀ (b' : Polynomial ℕ) (f' : ∀ j, Guess j),
    (∀ j i, Builds (wires j) {fun v ↦ f' j v i} (b'.eval j)) →
    ∃ (c' : Polynomial ℕ) (g' : ∀ j, Guess j) (p r' l h u t b : Polynomial ℕ)
      (sets : ∀ j, Finset (Feedback.Plan j)) (a : ∀ j, Menu j) (q : ∀ j, ProbComp (Feedback.Plan j))
      (v : ∀ j, Schedule j) (w : ∀ j, ProbComp (Feedback.Plan j)),
      (∀ j i, Builds (wires j) {fun z ↦ g' j z i} (c'.eval j)) ∧
      Sparse a ∧ Scheduled v ∧ FewPlans sets ∧ negligible (fun j ↦ ENNReal.ofReal
        (portion j (AfterPlans j (f' j) (t.eval j) (b.eval j) (sets j)
          (Hidden j (f' j) (Survives j (p.eval j+1) (f' j) (g' j)
          (r'.eval j) (l.eval j+1) (h.eval j+1) (a j) (q j)) (v j) (w j) (u.eval j+1)))))


include hl in
theorem hidden_iff_orbit : HiddenRemaining ↔ OrbitRemaining := by
  constructor
  · intro h b' f' hf'
    obtain ⟨c',g',p,r',l,u,z,a,q,v,w,hg',ha,hv,he⟩ := h b' f' hf'
    let sets := fun j ↦ ({fun _ ↦ false} : Finset (Feedback.Plan j))
    have ht : FewPlans sets := ⟨1,by simp [sets]⟩
    refine ⟨c',g',p,r',l,u,z,1,1,sets,a,q,v,w,hg',ha,hv,ht,?_⟩
    exact (plans_iff hl b' f' hf' 1 1 sets ht _).mp he
  intro h b' f' hf'
  obtain ⟨c',g',p,r',l,u,z,t,b,sets,a,q,v,w,hg',ha,hv,ht,he⟩ := h b' f' hf'
  exact ⟨c',g',p,r',l,u,z,a,q,v,w,hg',ha,hv,(plans_iff hl b' f' hf' t b sets ht _).mpr he⟩

include hl in
theorem circular_iff_orbit : Circular ↔ OrbitRemaining :=
  (circular_iff_hidden hl).trans (hidden_iff_orbit hl)

include hl in
theorem binary_iff_orbit : BinarySearch.Secure ↔ OrbitRemaining :=
  (binary_iff_hidden hl).trans (hidden_iff_orbit hl)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
