import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutTableInput

/-! # Polynomial cost and availability of table evaluations for every circuit -/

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

variable {l : ℕ}

def tableInputs (l : ℕ) : Set (CutTable k l) :=
  {a | ∃ f' ∈ systemWires k, ∃ τ : Secret k → Fin l, a = fiberTable k f' τ}

def evaluated (F : System k → Bool) (a : CutTable k l) (n : ℕ) :=
  a.wire = F ∧ ∃ A, TableSteps k l (tableInputs k l) A n ∧ a ∈ A

theorem evaluation_exists (F : System k → Bool) (hf : Builds (systemWires k) {F} m)
    (τ : Secret k → Fin l) :
    ∃ a : CutTable k l, evaluated k F a m := by
  have hs : systemWires k ⊆ CutTable.wire '' tableInputs k l :=
    fun d hd ↦ ⟨fiberTable k d τ,⟨d,hd,τ,rfl⟩,rfl⟩
  obtain ⟨A,ha,hu⟩ := table_lift k τ hf _ hs
  obtain ⟨a,ha',he⟩ := hu (Set.mem_singleton F)
  exact ⟨a,he,A,ha,ha'⟩

theorem evaluation_run (hk : 1 ≤ k) (F : System k → Bool) (a : CutTable k l)
    (h : evaluated k F a m) : tableRun k F a (entryCost.eval k) m := by
  obtain ⟨he,A,hA,ha⟩ := h
  refine ⟨he,_,A,hA,ha,?_⟩
  rintro _ ⟨d,hd,τ,rfl⟩
  exact wire_ready k hk d hd τ

noncomputable def runCost (L J : Polynomial ℕ) :=
  J * (L*2 * ((L*2*(L*2)) * (entryCost+entryCost+1+1))) + L*(entryCost+1)

theorem evaluation_cost (hk : 1 ≤ k) (L J : Polynomial ℕ) (F : System k → Bool)
    (a : CutTable k (L.eval k)) (h : evaluated k F a (J.eval k)) :
    Builds (systemWires k) {possibleCut k a} ((runCost L J).eval k) := by
  simp only [runCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,Polynomial.eval_ofNat]
  exact run_gates k F a (evaluation_run k hk F a h)

theorem evaluation_cover (F : System k → Bool) (a : CutTable k l)
    (h : evaluated k F a m) : coversCuts k F (possibleCut k a) := by
  rw [← h.1]
  exact table_cover k a

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
