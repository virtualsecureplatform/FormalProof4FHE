import FormalProof4FHE.LWE.GSWOneCircularOneSquareCoefficient

/-! # Equivalence of the square and product comparisons -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OneSquare
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open ActiveSet (Full)
open IntervalCover (noise radiusAt)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open HighWord (hi extra)
open OneProduct (product)

/-! ## The square row and its baseline with the identical mask and noise -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "d" => aux k
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "L" => ((aux k)*(aux k))
local notation "Q" => (modulus (FreeSet.index k))^(aux k * aux k)
local notation "S" => WideCenter.radius k
local notation "R" => WideCenter.depth k
local notation "G" => ZMod (((modulus (FreeSet.index k))^(aux k * aux k))^2)
local notation "BigRow" => (Fin (aux k) → ZMod
  (((modulus (FreeSet.index k))^(aux k * aux k))^2)) ×
  ZMod (((modulus (FreeSet.index k))^(aux k * aux k))^2)

abbrev Input := BigRow
abbrev signals := RadixDrift.inputs (Q^2) d (w*L*2)

def sample : ProbComp (Input k) := HighWord.source p L S R (term k)

def plain : ProbComp (Input k) := HighWord.source p L S R (0 : Ks → G)

noncomputable def change (F : Input k → ProbComp Bool) :=
  |score (sample k) F - score (plain k) F|

noncomputable def bias (F : Input k → ProbComp Bool) :=
  |score (plain k) F - score ($ᵗ (Input k)) F|

theorem digits : Q = 2^(w*L) := by rw [modulus_eq,← pow_mul]

theorem put {F : Input k → ProbComp Bool} {u : ℕ} (hf : Mixture (signals k) F u) :
    Mixture (OneProduct.signals k) (extra F) u :=
  HighWord.extra_size (digits k) hf

theorem get {F : OneProduct.Input k → ProbComp Bool} {u : ℕ}
    (hf : Mixture (OneProduct.signals k) F u) :
    Mixture (signals k) (F ∘ HighWord.project) u :=
  HighWord.project_size (digits k) hf

theorem price : Reduction.loss L S R (d+1) ≤ ProductBaseline.err k := by
  unfold ProductBaseline.err Reduction.loss
  gcongr
  omega

theorem genuine (hd : 3 ≤ d) (F : Input k → ProbComp Bool) :
    |score (sample k) F - score (OneProduct.source k) (extra F)| ≤ ProductBaseline.err k := by
  have hl : 0 < L := by positivity
  have h := HighWord.compare p L S R hl (term k) F
  rw [upper k hd] at h
  exact h.trans (price k)

theorem ordinary (hd : 3 ≤ d) (F : Input k → ProbComp Bool) :
    |score (plain k) F - score (ProductBaseline.zero k) (extra F)| ≤ ProductBaseline.err k := by
  have hl : 0 < L := by positivity
  have h := HighWord.compare p L S R hl (0 : Ks → G) F
  have he : hi ∘ (0 : Ks → G) = 0 := by funext s; simp [HighWord.hi,WordPacking.zero]
  rw [he] at h
  exact h.trans (price k)

theorem bridge (hd : 3 ≤ d) (F : Input k → ProbComp Bool) :
    |change k F - ProductBaseline.change k (extra F)| ≤ 2*ProductBaseline.err k := by
  unfold change ProductBaseline.change
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_comm,two_mul]
  refine (abs_sub_le _ 0 _).trans ?_
  rw [sub_zero,zero_sub,abs_neg]
  exact add_le_add (genuine k hd F) (ordinary k hd F)

theorem baseline (hd : 3 ≤ d) (F : Input k → ProbComp Bool) :
    bias k F ≤ ProductBaseline.err k + ProductBaseline.gap k (extra F) := by
  rw [bias,HighWord.uniform]
  exact (abs_sub_le _ _ _).trans (add_le_add (ordinary k hd F) le_rfl)

theorem projected (hd : 3 ≤ d) (F : OneProduct.Input k → ProbComp Bool) :
    |change k (F ∘ HighWord.project) - ProductBaseline.change k F| ≤
        2*ProductBaseline.err k := by
  have h := bridge k hd (F ∘ HighWord.project)
  rwa [ProductBaseline.change,HighWord.erase,HighWord.erase] at h

end

/-! ## Equivalence of the single square and single product comparisons -/

section
local notation "regular" => OuterLWE.Secure FreeSet.index aux

abbrev Readers := ∀ i, Input i → ProbComp Bool

def Efficient (P : Polynomial ℕ) (F : Readers) :=
  ∀ i, Mixture (signals i) (F i) (P.eval i)

def Near (F : Readers) := negligible (fun i ↦ ENNReal.ofReal (change i (F i)))
def Private := ∀ P G, Efficient P G → Near G

theorem zero_private (hl : regular) (P : Polynomial ℕ) (F : Readers) (hf : Efficient P F) :
    negligible (fun i ↦ ENNReal.ofReal (bias i (F i))) := by
  have hh := ProductBaseline.security hl P (fun i ↦ extra (F i)) (fun i ↦ put i (hf i))
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add ProductBaseline.small hh)
  filter_upwards [large] with i hi
  exact ENNReal.ofReal_le_ofReal (baseline i hi (F i))

theorem reader_iff (F : Readers) : Near F ↔ ProductBaseline.Near (fun i ↦ extra (F i)) := by
  apply ActiveSet.negligible_iff (PackedRange.twice ProductBaseline.small)
  filter_upwards [large] with i hi
  exact bridge i hi (F i)

theorem project_iff (F : OneProduct.Readers) :
    Near (fun i ↦ F i ∘ HighWord.project) ↔ ProductBaseline.Near F := by
  apply ActiveSet.negligible_iff (PackedRange.twice ProductBaseline.small)
  filter_upwards [large] with i hi
  exact projected i hi (F i)

theorem private_iff : Private ↔ ProductBaseline.Private := by
  constructor
  · exact fun h P F hf ↦ (project_iff F).mp (h P _ fun i ↦ get i (hf i))
  exact fun h P F hf ↦ (reader_iff F).mpr (h P _ fun i ↦ put i (hf i))

def read (k : ℕ) (F : ViewObserver k) : Input k → ProbComp Bool :=
  OneProduct.read k F ∘ HighWord.project

theorem compiled (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    DigitSlice.Secure noise F ↔ Near (fun i ↦ read i (F i)) :=
  (ProductBaseline.compiled hl P F hf).trans (project_iff _).symm

theorem full_iff (hl : regular) : Full ↔ ∀ P F, Small F P → Near (fun i ↦ read i (F i)) :=
  ⟨fun h P F hf ↦ (compiled hl P F hf).mp (h P F hf),
    fun h P F hf ↦ (compiled hl P F hf).mpr (h P F hf)⟩

theorem family (hl : regular) (hp : Private) : Operational.Reusable noise ∧ Full :=
  ProductBaseline.family hl (private_iff.mp hp)

end

end FormalProof4FHE.LWE.GSWOneCircular.OneSquare
