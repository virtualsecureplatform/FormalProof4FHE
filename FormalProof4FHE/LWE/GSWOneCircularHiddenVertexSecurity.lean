import FormalProof4FHE.LWE.GSWOneCircularHiddenVertexSmooth

/-! # A hidden vertex comparison for the full stored-key game -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HiddenVertex
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ActiveSet (Full)
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open SingleHint (read)

section
local notation "regular" => OuterLWE.Secure FreeSet.index FreeSet.aux

open SingleHint (Tests Admissible)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

def Near (D : Tests) := negligible (fun i ↦ ENNReal.ofReal (jump i (D i)))

def Private := ∀ (P : Polynomial ℕ) (D : Tests), Admissible P D → Near D

theorem enough : ∀ᶠ i in atTop, 0 < aux i := by
  filter_upwards [FreeSet.ready] with i hi
  have hp := hi.2.1
  unfold aux width scale
  positivity

theorem scaled_iff (D : Tests) :
    negligible (fun i ↦ ENNReal.ofReal (resample i (D i))) ↔ Near (fun i ↦ smooth i (D i)) := by
  constructor
  · intro hs
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hs hs)
    filter_upwards [enough] with i hi
    apply ENNReal.ofReal_le_ofReal
    rw [identity,← two_mul,← mul_assoc]
    exact le_mul_of_one_le_left (abs_nonneg _) (FlipAverage.lower hi)
  intro hs
  unfold Near at hs
  refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal ?_) (scaled (size^2) hs)
  rw [identity,Polynomial.eval_pow,size_eq,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right ((FlipAverage.upper _).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (IntervalTriangle.room i)) _))
    (abs_nonneg _)

theorem equivalent (hl : regular) (P : Polynomial ℕ) (D : Tests) (hd : Admissible P D) :
    SingleHint.Near D ↔ Near (fun i ↦ smooth i (D i)) := by
  obtain ⟨δ,_,he,hc⟩ := OuterLWE.uniform_cost FreeSet.index aux hl (FirstMask.budget P)
  rw [← SingleHint.equivalent hl P D hd,← scaled_iff]
  exact ActiveSet.negligible_iff he (Eventually.of_forall fun i ↦ close i (P := P) (hd i) (hc i))

theorem private_iff (hl : regular) : SignedError.Private ↔ Private := by
  rw [SingleHint.private_iff hl]
  constructor
  · intro hs P D hd
    choose x hx using fun i ↦ worst i (D i)
    have hh : Admissible P (fun i ↦ rotate i (x i) (D i)) := fun i ↦ rotated _ _ (hd i)
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
      ((SingleHint.equivalent hl P D hd).mpr (hs _ _ hd))
      ((SingleHint.equivalent hl P _ hh).mpr (hs _ _ hh)))
    filter_upwards [enough] with i hi
    exact ENNReal.ofReal_le_ofReal (reverse i hi _ (hx i))
  intro hs P D hd
  exact (equivalent hl P D hd).mpr (hs P _ (fun i ↦ fitted _ (hd i)))

theorem compiled (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    DigitSlice.Secure noise F ↔ Near (fun i ↦
      smooth i (read i (IntervalTriangle.observer i (F i)))) :=
  (SingleHint.compiled hl P F hf).trans
    (equivalent hl (FirstMask.budget (NativeTriangle.budget P)) _
      (fun i ↦ SingleHint.build i _ (IntervalTriangle.efficient i P _ (hf i))))

theorem full_iff (hl : regular) : Full ↔ ∀ (P : Polynomial ℕ) (F : Observers), Small F P →
    Near (fun i ↦ smooth i (read i (IntervalTriangle.observer i (F i)))) :=
  ⟨fun hs P F hf ↦ (compiled hl P F hf).mp (hs P F hf),
    fun hs P F hf ↦ (compiled hl P F hf).mpr (hs P F hf)⟩

theorem sufficient (hl : regular) (hs : Private) : Full :=
  SignedError.sufficient hl ((private_iff hl).mpr hs)

end

end FormalProof4FHE.LWE.GSWOneCircular.HiddenVertex
