import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleBitProduct

/-! # Selecting words by random mask shifts -/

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


variable (t : ↥S → Bool)

def selected : Secret k := fun j ↦ decide (j ∈ S)
def fill : Secret k := fun j ↦ if hj : j ∈ S then t ⟨j,hj⟩ else false

theorem keep_eq (s : Secret k) :
    keep k (selected k S) s = keep k (selected k S) (fill k S t) ↔ takeBits k S s = t := by
  constructor
  · intro h
    funext j
    simpa [keep,selected,fill,takeBits,j.property] using congrFun h j.val
  intro h
  funext j
  by_cases hj : j ∈ S
  · simpa [keep,selected,fill,takeBits,hj] using congrFun h ⟨j,hj⟩
  simp [keep,selected,hj]

def offset (A : AType) := Leakage.shift k (selected k S) (fill k S t) A

noncomputable def sliceGap := expectation ($ᵗ Secret k) fun s ↦
  if takeBits k S s = t then centered k Q (readout k D) s else 0

theorem isolate_word :
    sliceGap k D S t = expectation ($ᵗ AType) fun A ↦
      Leakage.gap k Q (fun x ↦ readout k D (x + offset k S t A)) := by
  unfold Leakage.gap sliceGap
  rw [Public.swap]
  apply congrArg (expectation _)
  funext s
  simp only [centered,mean_add]
  have he (p : AType → ℝ) (c : ℝ) :
      (expectation ($ᵗ AType) fun A ↦ p A - c) = expectation ($ᵗ AType) p - c := by
    rw [SquaredBias.expectation_sub,expectation_const]
  rw [he,Public.swap]
  simp only [offset,restrict_law,keep_eq]
  split
  · rfl
  rw [expectation_const,sub_self]

variable (F : ∀ j, Guess j) (hf : ∀ j i, Builds (wires j) {fun v ↦ F j v i} (B.eval j))
    (sets : ∀ j, Finset (Fin (dimension j))) (hm : ∀ j, BitFeatures j r (F j))

include hl hf hm in
theorem slice_secure (P : Polynomial ℕ) (hr : ∀ j, r^(sets j).card+1 ≤ P.eval j)
    (words : ∀ j, ↥(sets j) → Bool) :
    negligible (fun j ↦ ENNReal.ofReal |sliceGap j (agree j (F j) (sets j) (words j))
      (sets j) (words j)|) := by
  let o := fun j ↦ agree j (F j) (sets j) (words j)
  have hs : Small o (size * (B+1+1)) := by
    intro j
    simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,size_eq]
    exact agree_size _ _ _ _ _ (hf j)
  have ha : ∀ j, Shared j (o j) (P.eval j) :=
    fun j ↦ widen _ _ (agree_features _ _ _ _ (hm j) _ _ rfl) (hr j)
  let g := fun j (y : Batch j) ↦ |Leakage.gap j
    (StoredParity.signal (native j) (publicSamples j)) (fun x ↦ readout j (o j) (x+y))|
  choose w _ hw using fun j ↦ Finset.exists_max_image Finset.univ (g j) Finset.univ_nonempty
  refine negligible_of_le ?_ (shared_gap o hl _ hs P ha w)
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [isolate_word]
  exact bounded _ _ (fun A ↦ hw j (offset j (sets j) (words j) A) (Finset.mem_univ _))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
