import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutExpansion

/-! # Binary LWE controls all signed expansions of polynomial mass -/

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

open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled eventually_small)

def represented (R₁ : Rule k) (b l : ℕ) :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → CutBranch k) (c : ι → ℝ),
    expands k R₁ a c ∧ (∀ i, CutBranch.ready k (a i) b) ∧ ∑ i, |c i| ≤ (l:ℝ)

theorem expansion_secure (hl : Hard dimension) (P L J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i (hk : 3 ≤ i) (r : Slots i) (R₁ : Rule i) (F : System i → Bool),
        represented i R₁ (P.eval i) (L.eval i) →
        Builds (systemWires i) {F} (J.eval i) →
        |ruleMean i hk r R₁ F - uniformMean i F| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := branch_secure hl P J
  refine ⟨_,scaled L hε,?_⟩
  rintro i hk r R₁ F ⟨ι,inst,a,c,ha,hg,hc⟩ hf
  rw [expand_gap i hk r R₁ a c ha F]
  have hn : 0 ≤ ε i := by
    let d : CutBranch i := ⟨fun _ ↦ false,fun _ ↦ false,fun _ ↦ false,
      fun j ↦ j.val.1,fun _ _ ↦ false⟩
    have hd : CutBranch.ready i d (P.eval i) :=
      ⟨fun _ _ _ ↦ rfl,fun _ _ _ ↦ rfl,(Builds.constant _ _).budget (Nat.zero_le _),
        fun _ ↦ (Builds.constant _ _).budget (Nat.zero_le _)⟩
    exact (abs_nonneg _).trans (h i hk r d F hd hf)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ j, |c j| * ε i) (Finset.sum_le_sum ?_) ?_
  · intro j _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h i hk r _ F (hg j) hf) (abs_nonneg _)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hc hn

theorem represented_by_choice {ι : Type} [Fintype ι] (R₁ : Rule k)
    (a : ι → CutBranch k) (b l : ℕ) (hc : Fintype.card ι ≤ l)
    (ha : ∀ i, CutBranch.ready k (a i) b)
    (choose : Secret k → System k → ι)
    (h : ∀ s X i, CutBranch.active k (a i) s X ↔ i = choose s X)
    (he : ∀ s X, branchRule k (a (choose s X)) s X = R₁ s X) :
    represented k R₁ b l := by
  refine ⟨ι,inferInstance,a,fun _ ↦ 1,?_,ha,by simpa using hc⟩
  intro s X g
  simp [h,he]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
