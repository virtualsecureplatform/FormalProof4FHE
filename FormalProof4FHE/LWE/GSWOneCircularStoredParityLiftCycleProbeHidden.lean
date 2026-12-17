import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleProbeRetained

/-! # Remaining structured binary search after adaptive projections -/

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

variable (e : Sample k → Prop) (A : Schedule k) (law : ProbComp (Feedback.Plan k)) (b : ℕ)

def Hidden (x : X) :=
  e x ∧ (b:ℝ) * visibleMass k f A law x < 1

theorem hidden_bounds :
    portion k (Hidden k f e A law b) ≤ portion k e ∧
    portion k e ≤ portion k (Hidden k f e A law b) +
      b * expectation src (visibleMass k f A law) := by
  constructor
  · apply Span.mono_E
    intro x
    unfold Hidden
    split_ifs <;> grind
  rw [portion,portion,← expectation_const_mul,← expectation_add]
  apply Span.mono_E
  intro x
  have hn : 0 ≤ visibleMass k f A law x := by
    rw [← expectation_const law (0:ℝ)]
    apply Span.mono_E
    intro q
    split <;> norm_num
  have := mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hn
  unfold Hidden
  split_ifs <;> grind

variable (F : ∀ j, Guess j) (hf : ∀ j i, Builds (wires j) {fun v ↦ F j v i} (B.eval j))
    (events : ∀ j, Sample j → Prop) (menus : ∀ j, Schedule j)
    (laws : ∀ j, ProbComp (Feedback.Plan j)) (H : Polynomial ℕ)

include hl hf in
theorem hidden_iff (h : Scheduled menus) :
    negligible (fun j ↦ ENNReal.ofReal (portion j (events j))) ↔
    negligible (fun j ↦ ENNReal.ofReal
      (portion j (Hidden j (F j) (events j) (menus j) (laws j) (H.eval j+1)))) := by
  constructor
  · exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (hidden_bounds j _ _ _ _ _).1)
  intro hu
  refine negligible_of_le ?_ (negligible_ofReal_add hu
    (scaled (H+1) (visible_average hl B F hf menus laws h)))
  intro j
  rw [Polynomial.eval_add,Polynomial.eval_one]
  exact ENNReal.ofReal_le_ofReal (hidden_bounds j _ _ _ _ _).2

def HiddenRemaining : Prop :=
  ∀ (b' : Polynomial ℕ) (f' : ∀ j, Guess j),
    (∀ j i, Builds (wires j) {fun v ↦ f' j v i} (b'.eval j)) →
    ∃ (c' : Polynomial ℕ) (g' : ∀ j, Guess j) (p r' l h u : Polynomial ℕ)
      (a : ∀ j, Menu j) (q : ∀ j, ProbComp (Feedback.Plan j))
      (v : ∀ j, Schedule j) (w : ∀ j, ProbComp (Feedback.Plan j)),
      (∀ j i, Builds (wires j) {fun z ↦ g' j z i} (c'.eval j)) ∧
      Sparse a ∧ Scheduled v ∧ negligible (fun j ↦ ENNReal.ofReal
        (portion j (Hidden j (f' j) (Survives j (p.eval j+1) (f' j) (g' j)
          (r'.eval j) (l.eval j+1) (h.eval j+1) (a j) (q j)) (v j) (w j) (u.eval j+1))))

include hl in
theorem sparse_iff_hidden : SparseRemaining ↔ HiddenRemaining := by
  constructor
  · intro h b' f' hf'
    obtain ⟨c',g',p,r',l,u,a,q,hg',ha,he⟩ := h b' f' hf'
    let v : ∀ j, Schedule j := fun j _ ↦ a j
    have hv : Scheduled v := fun _ ↦ ha
    refine ⟨c',g',p,r',l,u,1,a,q,v,q,hg',ha,hv,?_⟩
    exact (hidden_iff hl b' f' hf' _ v q 1 hv).mp he
  intro h b' f' hf'
  obtain ⟨c',g',p,r',l,u,z,a,q,v,w,hg',ha,hv,he⟩ := h b' f' hf'
  exact ⟨c',g',p,r',l,u,a,q,hg',ha,(hidden_iff hl b' f' hf' _ v w z hv).mpr he⟩

include hl in
theorem circular_iff_hidden : Circular ↔ HiddenRemaining :=
  (circular_iff_sparse hl).trans (sparse_iff_hidden hl)

include hl in
theorem binary_iff_hidden : BinarySearch.Secure ↔ HiddenRemaining :=
  (binary_iff_sparse hl).trans (sparse_iff_hidden hl)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
