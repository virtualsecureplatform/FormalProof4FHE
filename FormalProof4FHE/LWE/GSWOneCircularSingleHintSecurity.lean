import FormalProof4FHE.LWE.GSWOneCircularSingleHintDecode

/-! # One-table hint security and the exact stored comparison -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SingleHint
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
open IntervalOrdinary (Readers Efficient)

open PairSyndrome (offset hint)
open SignedError (turn symmetric)

/-! ## A uniform bound for every observer at each fixed hint -/

section
variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "Test" => Table k → ProbComp Bool
local notation "S" => signals k
local notation "ideal" => ($ᵗ Table k)
local notation "cost" a:arg δ:arg => NativeSpread.SmallCost (modulus (FreeSet.index k)) (aux k) (count k)
  (width (FreeSet.index k)) a (narrow (FreeSet.index k)) δ
local notation "sym" => symmetric (narrow (FreeSet.index k))
local notation "Joint" => Bits (Nat.choose (aux k) 2) → Table k → ProbComp Bool

def Fits (D : Joint) (a : ℕ) := ∀ h, Mixture S (D h) a

noncomputable def bias (D : Joint) := |blind k D - uniform k D|

noncomputable def loss (D : Joint) := |real k D - uniform k D|

noncomputable def gap (D : Joint) := |real k D - blind k D|

theorem build (P : Polynomial ℕ) {F : Test} (hf : Mixture S F (P.eval k)) :
    Fits k (read k F) ((FirstMask.budget P).eval k) :=
  fun h ↦ SignedError.build k P h (offset k h) hf

theorem built (P : Polynomial ℕ) {D : Joint} (hd : Fits k D (P.eval k)) :
    Fits k (aligned k D) ((FirstMask.budget P).eval k) := by
  intro h
  have he : aligned k D h = D h ∘ turn h (shiftBack k h) :=
    funext fun X ↦ congrArg (D h) (invert k h X)
  rw [he]
  exact SignedError.build k P h _ (hd h)

theorem reference (D : Joint) : uniform k D = 𝔼 h, score ideal (aligned k D h) := by
  refine Finset.expect_congr rfl fun h _ ↦ ?_
  simp only [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  exact Fintype.expect_equiv (decode k h) _ _ fun X ↦ by simp [aligned]

theorem projection (F : Test) :
    loss k (read k F) = SignedError.error k sym F := by
  unfold loss SignedError.error
  rw [exact_reader]
  simp only [uniform, read, decode, SignedError.uniform, Finset.expect_const Finset.univ_nonempty]

theorem maximum (D : Joint) : ∃ h,
    loss k D ≤ SignedError.error k sym (aligned k D h) := by
  obtain ⟨h,_,hm⟩ := Finset.exists_max_image Finset.univ
    (fun h ↦ SignedError.error k sym (aligned k D h)) Finset.univ_nonempty
  refine ⟨h,?_⟩
  rw [loss, true_law, reference, ← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty hm)

theorem finite (P : Polynomial ℕ) {D : Joint} (hd : Fits k D (P.eval k))
    {δ : ℝ} (hc : cost ((FirstMask.budget P).eval k) δ) : bias k D ≤ δ := by
  unfold bias blind uniform
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun h _ ↦ ?_)
  conv_lhs => rw [← Finset.expect_const (ι := Rows) Finset.univ_nonempty (score ideal (D h)),
    ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun t _ ↦ ?_)
  conv_lhs => rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty (score ideal (D h)),
    ← Finset.expect_sub_distrib]
  simp only [formula]
  exact (Finset.abs_expect_le _ _).trans (SignedError.finite k P (hd h) (hidden k t) hc)

theorem close (D : Joint) : |loss k D - gap k D| ≤ bias k D := by
  unfold loss gap bias
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left]

end

/-! ## A one-table binary linear hint characterization -/

section
local notation "regular" => OuterLWE.Secure FreeSet.index FreeSet.aux
local notation "Joint" i:arg => Bits (Nat.choose (aux i) 2) → Table i → ProbComp Bool

abbrev Tests := ∀ i, Bits (Nat.choose (aux i) 2) → Table i → ProbComp Bool

def Admissible (P : Polynomial ℕ) (D : Tests) := ∀ i, Fits i (D i) (P.eval i)

def Near (D : Tests) := negligible (fun i ↦ ENNReal.ofReal (gap i (D i)))

def Private := ∀ (P : Polynomial ℕ) (D : Tests), Admissible P D → Near D

theorem baseline (hl : regular) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i, ∀ D : Joint i, Fits i D (P.eval i) → bias i D ≤ δ i := by
  obtain ⟨δ,_,hd,hc⟩ := OuterLWE.uniform_cost FreeSet.index aux hl (FirstMask.budget P)
  exact ⟨δ,hd,fun i _ hf ↦ finite i P hf (hc i)⟩

theorem equivalent (hl : regular) (P : Polynomial ℕ) (D : Tests) (hd : Admissible P D) :
    negligible (fun i ↦ ENNReal.ofReal (loss i (D i))) ↔ Near D := by
  obtain ⟨δ,he,hp⟩ := baseline hl P
  exact ActiveSet.negligible_iff he (Eventually.of_forall fun i ↦ (close i _).trans (hp i _ (hd i)))

theorem selected (hl : regular) (P : Polynomial ℕ) (F : Readers) (hf : Efficient P F) :
    SignedError.Near F ↔ Near (fun i ↦ read i (F i)) := by
  rw [← equivalent hl (FirstMask.budget P) _ (fun i ↦ build i P (hf i))]
  simp only [projection,SignedError.Near]

theorem private_iff (hl : regular) : SignedError.Private ↔ Private := by
  constructor
  · intro hs P D hd
    apply (equivalent hl P D hd).mp
    choose h hh using fun i ↦ maximum i (D i)
    exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (hh i))
      (hs (FirstMask.budget P) (fun i ↦ aligned i (D i) (h i))
        (fun i ↦ built i P (hd i) (h i)))
  intro hs P F hf
  exact (selected hl P F hf).mpr (hs (FirstMask.budget P) _ (fun i ↦ build i P (hf i)))

theorem compiled (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    DigitSlice.Secure noise F ↔ Near (fun i ↦ read i (IntervalTriangle.observer i (F i))) :=
  (SignedError.compiled hl P F hf).trans
    (selected hl (NativeTriangle.budget P) _ (fun i ↦ IntervalTriangle.efficient i P _ (hf i)))

theorem full_iff (hl : regular) : Full ↔ ∀ (P : Polynomial ℕ) (F : Observers), Small F P →
    Near (fun i ↦ read i (IntervalTriangle.observer i (F i))) :=
  ⟨fun hs P F hf ↦ (compiled hl P F hf).mp (hs P F hf),
    fun hs P F hf ↦ (compiled hl P F hf).mpr (hs P F hf)⟩

theorem sufficient (hl : regular) (hs : Private) : Full :=
  SignedError.sufficient hl ((private_iff hl).mpr hs)

end

end FormalProof4FHE.LWE.GSWOneCircular.SingleHint
