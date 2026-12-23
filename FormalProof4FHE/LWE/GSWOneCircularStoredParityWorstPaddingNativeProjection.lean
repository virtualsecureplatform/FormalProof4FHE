import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingNativeSearch

/-! # Projecting native ordinary samples onto the public input -/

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

open Disclosure.Selective.Counts (reduceWord)
local notation "draw" => Pair.instanceDraw N M (narrow k)

def prefixIndex (j : Fin r₀) : Fin M :=
  ⟨j.val,lt_of_lt_of_le j.isLt (by unfold count errorCount; omega)⟩

def initial : Pad k →+ (hi) where
  toFun A j i := reduceWord k (A i (prefixIndex k j))
  map_zero' := by funext j i; exact map_zero (reduceWord k)
  map_add' C E := by funext j i; exact map_add (reduceWord k) _ _

theorem initial_onto : Function.Surjective (initial k) := by
  intro A
  have he : Function.Injective (prefixIndex k) := fun _ _ h ↦ Fin.ext (congrArg (fun j : Fin M ↦ j.val) h)
  let F := fun j i ↦ ((A j i).val : R)
  refine ⟨Matrix.of fun i j ↦ Function.extend (prefixIndex k) F 0 j i,?_⟩
  funext j i
  change reduceWord k (Function.extend (prefixIndex k) F 0 (prefixIndex k j) i) = _
  rw [he.extend_apply]
  simp only [F,map_natCast,ZMod.natCast_zmod_val]

theorem initial_uniform (F : (hi) → ℝ) :
    (𝔼 C : Pad k, F (initial k C)) = 𝔼 A, F A := by
  let r := initial k
  have h (A : hi) : (𝔼 C, F (r C)) = 𝔼 C, F (r C + A) := by
    obtain ⟨E,rfl⟩ := initial_onto k A
    symm
    apply Fintype.expect_equiv (Equiv.addRight E)
    intro C
    exact congrArg F (map_add r C E).symm
  calc
    _ = 𝔼 A : hi, 𝔼 C, F (r C + A) := by
      simp_rw [← h]
      rw [Finset.expect_const Finset.univ_nonempty]
    _ = _ := by
      rw [Finset.expect_comm]
      have ht (C : Pad k) : (𝔼 A, F (r C + A)) = 𝔼 A, F A :=
        Fintype.expect_equiv (Equiv.addLeft (r C)) _ _ (fun _ ↦ rfl)
      simp_rw [ht]
      rw [Finset.expect_const Finset.univ_nonempty]

def initialBatch (X : Batch k) : pub :=
  (Recycle.rows (initial k X.1),fun j ↦ reduceWord k (X.2 (prefixIndex k j)))

theorem initial_real (s : Secret k) (A : Pad k) (e : Body k) :
    initialBatch k (A,binaryEmbed s ᵥ* A + e) =
      Recycle.encode (binaryEmbed s) (initial k A)
        (fun j ↦ reduceWord k (e (prefixIndex k j))) := by
  refine Prod.ext rfl ?_
  funext j
  change reduceWord k ((binaryEmbed s ᵥ* A) (prefixIndex k j) + e (prefixIndex k j)) =
    dotProduct (binaryEmbed s) (initial k A j) + _
  rw [map_add]
  congr 1
  simp only [vecMul,dotProduct,map_sum,map_mul,binaryEmbed]
  apply Finset.sum_congr rfl
  intro i _
  change reduceWord k (if s i then 1 else 0) * _ =
    (if s i then 1 else 0) * reduceWord k (A i (prefixIndex k j))
  split <;> simp

theorem initial_noise (x : R) (hx : x ∈ support (narrow k)) :
    (mag (reduceWord k x)).natAbs ≤ narrowPrecision k := by
  have h : ((mag x : ℤ) : Z) = reduceWord k x := by
    rw [← map_intCast (reduceWord k),LatticeCrypto.centeredRepr_eq_valMinAbs,ZMod.coe_valMinAbs]
  rw [← h]
  exact (centeredRepr_intCast_natAbs_le _).trans (narrow_support_bound k x hx)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
