import FormalProof4FHE.LWE.GSWOneCircularAssociatedSampler

/-! # Reusing the secret only in the second table -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.Associated
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily split_low split_large bits_fit scale_power scales)
open HelperEntropy (modulus_split)
open Recycle (rows encode)
open TableSeed (charge table Masks Errors Bounded)
open PrecisionGates (twoWidths)
open SplitSeed (judge signals)
open BoundedUniform (ticketWidth drawBits sampleFin evalDist_drawBits)

/-! ## The comparison with exactly the same law for each table separately -/

section

variable (m : DimFamily) (k : ℕ)
local notation "idx" => atRoot k
local notation "ok" => atRoot k ≤ k
local notation "Tr" => NativeTriangle.Table m k
local notation "eta" => NativeTriangle.cost m k

local notation "pairs" => Nat.choose (m.len k) 2

local notation "testFn" => NativeTriangle.Table m k × NativeTriangle.Table m k → ProbComp Bool

variable {S : Type} [Fintype S] (X : S → Bits (m.len k))
local notation "Pool" => S × Coins m k × Coins m k

def left (x : S) (r : Pool) := build m k (X x) false r.2.1
def right (x : S) (r : Pool) := build m k (X x) true r.2.2
def second (r : Pool) := build m k (X r.1) true r.2.2

omit [Fintype S] in
theorem first_ok : SplitSeed.Matches m k X (left m k X) false := by
  intro x r
  exact ⟨fill idx pairs r.2.1.1,fun i ↦ bounded _ _,rfl⟩

omit [Fintype S] in
theorem second_ok : SplitSeed.Matches m k X (right m k X) true := by
  intro x r
  exact ⟨fill idx pairs r.2.2.1,fun i ↦ bounded _ _,rfl⟩

theorem bill [Nonempty S] (hk : ok) :
    MaskLift.bill m k (fun x r ↦ rows.symm (left m k X x r).1) ≤ eta := by
  change (𝔼 _ : S, 𝔼 r : Pool, charge m k r.2.1.2) ≤ eta
  simp only [NativePad.avg_prod,Finset.expect_const Finset.univ_nonempty]
  exact MaskLift.uniform_charge m k hk

/-- The second branch resamples the secret of the quadratic table only. -/
noncomputable def gap (F : testFn) :=
  |𝔼 x, 𝔼 y, (score (sample m k (X x) (X x)) F - score (sample m k (X x) (X y)) F)|

theorem exact_gap (F : testFn) :
    gap m k X F = |SplitSeed.difference m k (left m k X) (right m k X)
      (fun _ ↦ ()) (fun _ ↦ second m k X) F| := by
  simp only [gap,expected,SplitSeed.difference,NativePad.avg_prod,
    Finset.expect_sub_distrib,left,right,second]

theorem marginals (G : Tr → ℝ) [Nonempty S] :
    (𝔼 x, 𝔼 r, G (right m k X x r)) = 𝔼 _ : S, 𝔼 r, G (second m k X r) := by
  simp only [right,second,NativePad.avg_prod,Finset.expect_const Finset.univ_nonempty]

end

/-! ## Relating the original stored-key game to two independent tables -/

section

variable (m : DimFamily) {S : ℕ → Type} [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (X : ∀ i, S i → Bits (m.len i))
local notation "Y" i:arg => Associated.left m i (X i)
local notation "Z" i:arg => Associated.right m i (X i)
local notation "W" i:arg => Associated.second m i (X i)
local notation "read" i:arg D:arg => SplitSeed.judge m i D

theorem good : SplitSeed.Good m (fun i ↦ Y i) := by
  unfold SplitSeed.Good MaskLift.Cheap
  refine negligible_of_eventuallyLE ?_ (NativeTriangle.cost_small m)
  filter_upwards [smaller] with i hi
  exact ENNReal.ofReal_le_ofReal (bill m i (X i) hi)

theorem circular_iff (hl : Hard twoWidths) (hx : BareTriangle.Ready m X) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal (gap m i (X i) (read i (D i)))) := by
  simp_rw [exact_gap]
  exact SplitSeed.independent_iff m X (fun i ↦ Y i) (fun i ↦ Z i) hl hx (good m X)
    (Eventually.of_forall fun i ↦ first_ok m i (X i))
    (Eventually.of_forall fun i ↦ second_ok m i (X i)) (fun i ↦ W i)

def Unlinked :=
  ∀ (P : Polynomial ℕ)
    (F : ∀ i, NativeTriangle.Table m i × NativeTriangle.Table m i → ProbComp Bool),
    (∀ᶠ i in atTop, Mixture (signals m i) (F i) (P.eval i)) →
      negligible (fun i ↦ ENNReal.ofReal (gap m i (X i) (F i)))

theorem sufficient (hl : Hard twoWidths) (hx : BareTriangle.Ready m X)
    (hs : Unlinked m X) : Circular := by
  apply (circular_iff m X hl hx).mpr
  intro P D hd
  exact hs (NativeTriangle.budget (SparseFlip.budget P)) (fun i ↦ read i (D i))
    (smaller.mono fun i hi ↦ SplitSeed.efficient m i hi P (D i) (hd i))

end

section

open ChoiceTable (blocks key admissible)
variable (l : ℕ)

theorem block (hl : Hard twoWidths) (h : 1 ≤ l) (ht : l ≤ 4) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal (gap (blocks l) i (key l i)
        (judge (blocks l) i (D i)))) := by
  have : ∀ i, Nonempty (ChoiceTable.Input l i) :=
    fun _ ↦ ⟨fun _ ↦ ⟨0,by unfold BlockChoice.cells; positivity⟩⟩
  exact circular_iff _ _ hl (admissible _ h ht)

end

end FormalProof4FHE.LWE.GSWOneCircular.Associated
