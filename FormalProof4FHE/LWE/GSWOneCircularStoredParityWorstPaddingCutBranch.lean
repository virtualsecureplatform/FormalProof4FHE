import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutFace

/-! # Public low-residue conditions and private partial assignments -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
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

local notation "Y" => Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)

local notation "r₀" => publicSamples k
local notation "vec" => Recycle.Vec (modulus k) N
local notation "src" => Recycle.Table vec r₀
variable {m : ℕ}

open Disclosure.Selective.Counts (radixSize upWord up_product upMask reducedSignal up_norm
  radix_factor downWord down_up_low digitWeight digit_small up_gates)
open TFHE.NoiseBounds
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "B" => GSWOneCircular.weight k
local notation "w" => (width k - cutoff k)
local notation "lo" => Fin (GSWOneCircular.weight k)
local notation "low" => Fin (publicSamples k) → Fin (dimension k) → Fin (GSWOneCircular.weight k)
local notation "hi" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "auxB" => BatchTranscript Z N M


local notation "T" => ZMod (radixSize k * radixSize k)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "coef" => digitWeight k ∘ GSWMixedStoredView.weight (native k) N r₀
local notation "kind" => shape (native k) N r₀

local notation "Square" => Matrix (Fin N) (Fin N) T
local notation "VectorT" => Fin N → T
local notation "NoiseT" => Edge k → T

local notation "MatE" => Matrix (Edge k) (Edge k) T
local notation "MatA" => Matrix (Edge k) (Fin N) T
local notation "E₀" => Fintype.card (Edge k)

open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage
  (keep shift atSecret mean restrict_law bounded)
open Correction.Affine.Rigidity.Public (swap)
local notation "errors" => ProbComp.sampleIID M (narrow k)

theorem face_secure (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i (hk : 3 ≤ i) (r : Slots i) (I t : Secret i) (G : System i → Bool),
        Builds (systemWires i) {G} (J.eval i) → |faceGap i hk r I t G| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := transformed_secure hl injectCost J
  refine ⟨ε,hε,?_⟩
  intro i hk r I t G hg
  rw [face_average]
  apply bounded
  intro A
  exact h i hk r _ G (add_rows_injective i _) (add_rows_gates i (by omega) _) hg

structure CutBranch where
  mask : Secret k
  value : Secret k
  guard : System k → Bool
  pivot : Pivot k
  label : Schedule k

def CutBranch.ready (a : CutBranch k) (b : ℕ) :=
  (∀ X Y₁, sameResidues k X Y₁ → a.guard X = a.guard Y₁) ∧
  lowSchedule k a.label ∧ Builds (systemWires k) {a.guard} b ∧ scheduleReady k a.label b

def CutBranch.active (a : CutBranch k) (s : Secret k) (X : System k) :=
  face k a.mask a.value s ∧ a.guard X = true

def guarded (a : CutBranch k) (F : System k → Bool) (X : System k) :=
  a.guard X && F X

theorem guarded_value (a : CutBranch k) (F : System k → Bool) (X : System k) :
    outputValue k (guarded k a F) X =
      if a.guard X then outputValue k F X else 0 := by
  cases h : a.guard X <;> simp [outputValue,guarded,h]

def branchTest (a : CutBranch k) (F : System k → Bool) :=
  guarded k a F ∘ pivotRows k a.pivot a.label

noncomputable def branchCost (P J : Polynomial ℕ) := pivotCost P + (P + J + 1)

theorem branch_gates (hk : 1 ≤ k) (a : CutBranch k) (F : System k → Bool)
    (P J : Polynomial ℕ) (ha : CutBranch.ready k a (P.eval k))
    (hf : Builds (systemWires k) {F} (J.eval k)) :
    Builds (systemWires k) {branchTest k a F} ((branchCost P J).eval k) := by
  have ht := combine ha.2.2.1 hf (· && ·)
  have hh := (pivot_gates k hk a.pivot a.label P ha.2.2.2).series
    (ht.subst (pivotRows k a.pivot a.label))
  simpa only [branchCost,Polynomial.eval_add,Polynomial.eval_one,pull,Set.image_singleton,
    Function.comp_def,branchTest,guarded] using! hh

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
