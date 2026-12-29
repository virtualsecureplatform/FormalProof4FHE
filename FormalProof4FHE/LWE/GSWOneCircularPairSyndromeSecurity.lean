import FormalProof4FHE.LWE.GSWOneCircularPairSyndromeColumns

/-! # Stored key security and selection by noisy linear equations with a binary hint -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PairSyndrome
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open ActiveSet (Full)
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)
open IntervalTriangle (Table signals)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FirstParity (given)
open TapePrivacy (maskMean)
open IntervalOrdinary (Readers Efficient)
open IntervalTriangle (observer)

/-! ## Exact scores for the dependent and independent hint experiments -/

section
variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Test" => Table k → ProbComp Bool
local notation "χ" => narrow (FreeSet.index k)
local notation "errs" => ProbComp.sampleIID (Nat.choose (aux k) 2) (narrow (FreeSet.index k))
local notation "ideal" => ($ᵗ Table k)
local notation "Z" => IntervalOrdinary.correction k
local notation "Both" => Bits (Nat.choose (aux k) 2) → Table k → Table k → ProbComp Bool

/-- Each bit of the hint selects one column from the two parallel tables. -/
def read (F : Test) : Both := fun h X Y ↦ F (choose (positions k h) X Y)

noncomputable def atCoins (s : Ks) (t h : Rows) (D : Both) :=
  joint χ s (tag k s t) (tag k s (other k t)) (D h)

noncomputable def related (D : Both) := 𝔼 s, 𝔼 t, atCoins k s t (hint k s t) D

noncomputable def independent (D : Both) := 𝔼 s, 𝔼 h, 𝔼 t, atCoins k s t h D

theorem at_true (s : Ks) (t : Rows) (F : Test) :
    atCoins k s t (hint k s t) (read k F) = score (given χ Z s) F := by
  unfold atCoins read
  rw [selected, matches_key, TapePrivacy.score_eq]

theorem related_eq (F : Test) :
    related k (read k F) = score (IntervalTriangle.source k) F := by
  change _ = score (PackedTriangle.source χ Z) F
  simp only [FirstParity.marginal, related, at_true, Finset.expect_const Finset.univ_nonempty]

theorem at_independent (s : Ks) (h : Rows) (F : Test) :
    (𝔼 t, atCoins k s t h (read k F)) =
      𝔼 u, expectation errs fun f ↦ maskMean s (f + tag k s u) F := by
  unfold atCoins read
  simp only [selected, alternate]
  exact Fintype.expect_equiv (pad k h) _ _ fun _ ↦ rfl

theorem independent_eq (F : Test) :
    independent k (read k F) =
      𝔼 u, 𝔼 s, expectation errs fun f ↦ maskMean s (f + tag k s u) F := by
  simp only [independent, at_independent, Finset.expect_const Finset.univ_nonempty]
  rw [Finset.expect_comm]

def randomPhase (s : Ks) (f : Ys) (u : Rows) := f + tag k s u

theorem covered (F : Test) : TapeAffine.Covered (randomPhase k) F 1 := by
  refine ⟨Rows, inferInstance, by simp, offset k, fun _ _ ↦ ⟨Function.Embedding.refl _, ?_⟩⟩
  intro i
  rfl

noncomputable def bias (F : Test) := |independent k (read k F) - score ideal F|

theorem control (F : Test) : bias k F ≤ TapeAffine.distance χ (randomPhase k) F := by
  unfold bias TapeAffine.distance
  rw [independent_eq]
  exact BoxTangent.averaged errs (fun u s f ↦ maskMean s (f + tag k s u) F) (score ideal F)

noncomputable def gap (F : Test) := |related k (read k F) - independent k (read k F)|

theorem bound (F : Test) : |IntervalTriangle.difference k F - gap k F| ≤ bias k F := by
  unfold IntervalTriangle.difference gap
  rw [related_eq]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left]
  exact le_rfl

end

/-! ## Equivalence to the binary linear hint game with column selection -/

section
local notation "regular" => OuterLWE.Secure FreeSet.index FreeSet.aux

theorem baseline (hl : regular) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ᶠ i in atTop, ∀ F : Table i → ProbComp Bool, Mixture (signals i) F (P.eval i) →
        bias i F ≤ δ i := by
  obtain ⟨δ,hd,hp⟩ := TapeAffine.secure hl P 1
  refine ⟨δ,hd,?_⟩
  filter_upwards [hp] with i hi
  intro F hf
  exact (control i F).trans (hi.2 _ inferInstance inferInstance _ F hf
    (by simpa only [Polynomial.eval_one] using covered i F))

def Near (F : Readers) := negligible (fun i ↦ ENNReal.ofReal (gap i (F i)))

theorem equivalent (hl : regular) (P : Polynomial ℕ) (F : Readers) (hf : Efficient P F) :
    negligible (fun i ↦ ENNReal.ofReal (IntervalTriangle.difference i (F i))) ↔ Near F := by
  obtain ⟨δ,hd,hp⟩ := baseline hl P
  refine ActiveSet.negligible_iff hd ?_
  filter_upwards [hp] with i hi
  exact (bound i _).trans (hi _ (hf i))

theorem compiled (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    DigitSlice.Secure noise F ↔ Near (fun i ↦ observer i (F i)) :=
  (IntervalTriangle.comparison hl P F hf).trans
    (equivalent hl (NativeTriangle.budget P) _ (fun i ↦ IntervalTriangle.efficient i P _ (hf i)))

theorem full_iff (hl : regular) :
    Full ↔ ∀ (P : Polynomial ℕ) (F : Observers), Small F P → Near (fun i ↦ observer i (F i)) :=
  ⟨fun hs P F hf ↦ (compiled hl P F hf).mp (hs P F hf),
    fun hs P F hf ↦ (compiled hl P F hf).mpr (hs P F hf)⟩

def Private := ∀ (P : Polynomial ℕ) (F : Readers), Efficient P F → Near F

theorem private_iff (hl : regular) : IntervalTriangle.Private ↔ Private :=
  ⟨fun hs P F hf ↦ (equivalent hl P F hf).mp (hs P F hf),
    fun hs P F hf ↦ (equivalent hl P F hf).mpr (hs P F hf)⟩

theorem sufficient (hl : regular) (hs : Private) : Full :=
  IntervalTriangle.sufficient hl ((private_iff hl).mpr hs)

end

end FormalProof4FHE.LWE.GSWOneCircular.PairSyndrome
