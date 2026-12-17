import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleProbeHidden

/-! # Hamming tails against the actual binary LWE secret -/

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

theorem plain_char (hs : S.Nonempty) :
    expectation src (errChar k f S) =
      probeGap k (fun s a ↦ 1 * wave k S s * wave k S (f (save a))) := by
  have hz : expectation blind (wave k S) = 0 := by
    simpa [funext (wave_word k S)] using uniform_cancel k S (fun _ ↦ false) hs
  have he (x : X) : errChar k f S x = wave k S x.1 * wave k S (f (save x.2)) := by
    unfold errChar wave
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    cases f (save x.2) j <;> cases x.1 j <;> norm_num [matchSign]
  rw [probe_gap_law]
  simp only [one_mul,mean,expectation_const_mul]
  conv_rhs => rhs; enter [2,s]; rw [mul_comm]
  rw [expectation_const_mul,hz,mul_zero,sub_zero]
  exact congrArg (expectation _) (funext he)

theorem answer_cost (hf : ∀ j, Builds (wires k) {fun v ↦ f v j} (B.eval k)) :
    SignedCost k (N*(B.eval k+1+1)) (fun a ↦ wave k S (f (save a))) := by
  have ht := signed_prod k S (B.eval k+1) (fun j a ↦ matchSign false (f (save a) j))
    (fun j ↦ show SignedCost k (B.eval k+1) _ from by
      refine ⟨fun v ↦ !(f v j),?_,?_⟩
      · exact Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.combine (hf j)
          (Builds.constant _ false) (fun a _ ↦ !a)
      intro a
      cases f (save a) j <;> simp [matchSign])
  obtain ⟨u,hu,he⟩ := ht
  exact ⟨u,hu.budget (Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ S)),he⟩

open Filter

variable (F : ∀ j, Guess j) (hf : ∀ j i, Builds (wires j) {fun v ↦ F j v i} (B.eval j))

include hl hf in
theorem plain_flat : Flat F source := by
  obtain ⟨ε,_,he,hb⟩ := weight_uniform (size*(B+1+1)) hl
  intro d
  let opts := fun j ↦ {s : Finset (Fin (dimension j)) // s.Nonempty}
  have inst (j) : Nonempty (opts j) := ⟨⟨Finset.univ,Finset.univ_nonempty⟩⟩
  choose p _ hp using fun j ↦ Finset.exists_max_image (Finset.univ : Finset (opts j))
    (fun a ↦ |expectation (source j) (errChar j (F j) a.val)|) Finset.univ_nonempty
  refine ⟨_,fun j ↦ abs_nonneg (expectation (source j) (errChar j (F j) (p j).val)),?_,
    fun j a ha _ ↦ hp j ⟨a,ha⟩ (Finset.mem_univ _)⟩
  refine negligible_of_eventuallyLE ?_ (scaled (Polynomial.C 2) (scaled (size+1) he))
  filter_upwards [eventually_ge_atTop 7] with j hj
  have hu := hb j
  rw [Polynomial.eval_mul,size_eq,Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one] at hu
  apply ENNReal.ofReal_le_ofReal
  rw [plain_char _ _ _ (p j).property,Polynomial.eval_C,Polynomial.eval_add,
    Polynomial.eval_one,size_eq,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  exact dense_sign j _ hj hu (answer_cost j B (F j) _ (hf j)) 1 abs_one

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
