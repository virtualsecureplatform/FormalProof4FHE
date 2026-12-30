import FormalProof4FHE.LWE.GSWOneCircularProductBaselinePlain

/-! # The remaining product comparison for the full fresh game -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ProductBaseline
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

open OneProduct (Input Readers Efficient)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)

noncomputable def change (G : Input k → ProbComp Bool) :=
  |score (OneProduct.source k) G - score (zero k) G|

theorem distance (G : Input k → ProbComp Bool) :
    |OneProduct.difference k G - change k G| ≤ gap k G := by
  unfold OneProduct.difference change gap
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left]

end

section
local notation "regular" => OuterLWE.Secure FreeSet.index aux

def Near (G : Readers) := negligible (fun i ↦ ENNReal.ofReal (change i (G i)))
def Private := ∀ P G, Efficient P G → Near G

theorem reader_iff (hl : regular) (P : Polynomial ℕ) (G : Readers) (hg : Efficient P G) :
    OneProduct.Near G ↔ Near G := by
  apply ActiveSet.negligible_iff (security hl P G hg)
  exact Eventually.of_forall fun i ↦ distance i _

theorem compiled (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    DigitSlice.Secure noise F ↔ Near (fun i ↦ OneProduct.read i (F i)) :=
  (OneProduct.compiled hl P F hf).trans (reader_iff hl (NativeTriangle.budget P) _
    (fun i ↦ OneProduct.efficient i P _ (hf i)))

theorem full_iff (hl : regular) : Full ↔ ∀ P F, Small F P →
    Near (fun i ↦ OneProduct.read i (F i)) :=
  ⟨fun h P F hf ↦ (compiled hl P F hf).mp (h P F hf),
    fun h P F hf ↦ (compiled hl P F hf).mpr (h P F hf)⟩

theorem private_iff (hl : regular) : OneProduct.Private ↔ Private :=
  ⟨fun h P G hg ↦ (reader_iff hl P G hg).mp (h P G hg),
    fun h P G hg ↦ (reader_iff hl P G hg).mpr (h P G hg)⟩

theorem family (hl : regular) (hp : Private) : Operational.Reusable noise ∧ Full :=
  OneProduct.family hl ((private_iff hl).mpr hp)

end

end FormalProof4FHE.LWE.GSWOneCircular.ProductBaseline
