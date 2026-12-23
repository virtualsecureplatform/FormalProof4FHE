import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanTop

/-! # Affine models up to errors of even parity -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

variable {t : ℕ} (A : Forms k t)

def paired (h : Secret k → Bool) : Prop :=
  ∃ τ : Secret k → Secret k, Function.Involutive τ ∧ (∀ a, τ a ≠ a) ∧ ∀ a, h (τ a) = h a

def expansion (v : V) (j : Fin N) :=
  ∃ (b : Fin t → Secret k) (h : Secret k → Bool), paired k h ∧
    ∀ a, step k (Point.orient k) (Point.gate k f) v a j =
      (h a ^^ sweep (fun l ↦ decide (encode (A v j l) a = b l)))

theorem read_expansion (v : V) (h : ∀ j, expansion k f A v j) :
    topBit k f v = readParity k A v := by
  funext j
  obtain ⟨b,g,⟨τ,hi,hn,he⟩,ha⟩ := h j
  unfold topBit readParity
  simp_rw [ha]
  rw [sweep_plus,sweep_cancel g τ hi hn he,Bool.false_xor]
  rw [sweep_exchange (fun a l ↦ decide (encode (A v j l) a = b l))]
  simp_rw [sweep_fiber]

noncomputable def absent :=
  expectation (source k) fun x ↦ if ∀ j, expansion k f A (save x.2) j then (0:ℝ) else 1

theorem error_le_absent : discrepancy k f (readParity k A) ≤ absent k f A := by
  apply Span.mono_E
  intro x
  by_cases he : ∀ j, expansion k f A (save x.2) j
  · rw [ite_eq_left he,ite_eq_left (read_expansion k f A _ he)]
  rw [ite_eq_right he]
  split <;> norm_num

theorem expansion_zero (v : V)
    (j : Fin N) (hzero : ∀ a, step k (Point.orient k) (Point.gate k f) v a j = false)
    (hn : 0 < N) : expansion k f (fun _ _ (_ : Fin 0) ↦ fun _ ↦ origin N) v j := by
  let i : Fin N := ⟨0,hn⟩
  refine ⟨fun _ ↦ origin N,fun _ ↦ false,⟨Degree.flip i,?_,?_,fun _ ↦ rfl⟩,?_⟩
  · intro x
    funext j
    by_cases hj : j = i <;> simp [Degree.flip,hj]
  · intro x hx
    have he := congrFun hx i
    simp [Degree.flip] at he
  intro a
  rw [hzero]
  simp [sweep,dot]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
