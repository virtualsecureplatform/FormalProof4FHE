import FormalProof4FHE.LWE.GSWOneCircularOneProductPrecision

/-! # Reducing the fresh stored comparison to one product translation -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OneProduct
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

open Recycle (rows)
open TriangleCenter (yes)
open NativeBias (uniform_average)
open FreeSet (aux)

open SeedEnvelope (original)
open IntervalTriangle (observer)

open TriangleShuffle (masks)
open TriangleCenter (center)

/-! ## Recovering acceptance on the original fresh GSW key -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "rad" => radiusAt k
local notation "retry" => retries k
local notation "offer" => ViewObserver k
local notation "a" => width k - width (FreeSet.index k) / 3
local notation "E" => IntervalTriangle.split k
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "honest" => GSWOneCircular.real (native k) (dimension k) (publicSamples k)
  (IntervalCover.noise k)
local notation "cost" => IntervalTriangle.cost k
local notation "fee" => (count k : ℝ) * (1/2:ℝ)^(width (FreeSet.index k))
local notation "p" => modulus (FreeSet.index k)
local notation "L" => ((aux k)*(aux k))
local notation "Q" => (modulus (FreeSet.index k))^(aux k * aux k)
local notation "S" => WideCenter.radius k
local notation "D" => WideCenter.room k
local notation "R" => WideCenter.depth k
local notation "V" => Fin (aux k) → ZMod ((modulus (FreeSet.index k))^(aux k * aux k))
local notation "Letters" => Fin ((aux k)*(aux k)) → ZMod
  ((modulus (FreeSet.index k))^(aux k * aux k))
local notation "Row" => (Fin (aux k) → ZMod ((modulus (FreeSet.index k))^(aux k * aux k))) ×
  ZMod ((modulus (FreeSet.index k))^(aux k * aux k))

def source : ProbComp (Input k) := RadixDrift.one p L S R (product k)

def read (F : offer) : Input k → ProbComp Bool := observer k F ∘ extract k

theorem point (hr : Room k) (F : offer) (s : Ks) (x : V) {f : Letters}
    (hf : f ∈ support (RadixDrift.coins Q L S R)) :
    |yes (read k F (output k s x f)) - center k F s| ≤
      WideCenter.cost k + original k (masksOf k x) := by
  obtain ⟨u,hu,he⟩ := valid k hr.1 hr.2.1 s x hf
  rw [read,Function.comp_apply,he]
  exact SeedEnvelope.point E g pub a (IntervalTriangle.small_split k)
    (IntervalTriangle.large_split k) (IntervalTriangle.lift k) (IntervalTriangle.factor k)
    (pow_dvd_pow 2 (IntervalTriangle.widths k).1) rfl rad retry D (WideCenter.scales k)
    (Restriction.reduce E g pub F) s (rows.symm (masksOf k x)) u hu

theorem fixed (hr : Room k) (F : offer) (s : Ks) (x : V) :
    |yes (RadixDrift.sample p L S R (read k F) (RadixDrift.equation s (product k s) x)) -
      center k F s| ≤ WideCenter.cost k + original k (masksOf k x) := by
  rw [yes,RadixDrift.sample,PartialSearch.event]
  rw [← expectation_const (RadixDrift.coins Q L S R) (center k F s)]
  exact NativeBias.iid_average _ _ _ fun _ hf ↦ point k hr F s x hf

theorem real (hr : Room k) (F : offer) :
    |score (source k) (read k F) - score honest F| ≤ WideCenter.cost k + fee := by
  rw [source,RadixDrift.evaluate,← TriangleCenter.mean]
  refine uniform_average _ _ fun s ↦ ?_
  rw [← Finset.expect_const (ι := V) Finset.univ_nonempty (center k F s),
    ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans
    ((Finset.expect_le_expect fun x _ ↦ fixed k hr F s x).trans ?_)
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,mask_mean]
  exact add_le_add le_rfl (masks k hr.2.2)

theorem ideal (F : offer) :
    |score ($ᵗ (Input k)) (read k F) - score fair F| ≤ cost := by
  have hh : score ($ᵗ (Input k)) (read k F) =
      𝔼 x : Row, yes (observer k F (extract k x)) := by
    rw [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
      ← Fintype.expect_eq_sum_div_card]
    rfl
  rw [hh,joint_mean k (fun X ↦ yes (observer k F X)),
    ← Finset.expect_const (ι := Tr) Finset.univ_nonempty (score fair F),← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (TriangleCenter.fair_bound k F)

end

/-! ## One product correction against a uniform wide row -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "honest" => GSWOneCircular.real (native k) (dimension k) (publicSamples k)
  (IntervalCover.noise k)
local notation "cost" => IntervalTriangle.cost k
local notation "d" => aux k
local notation "w" => width (FreeSet.index k)
local notation "fee" => (count k : ℝ) * (1/2:ℝ)^(width (FreeSet.index k))
local notation "p" => modulus (FreeSet.index k)
local notation "W" => IntervalTriangle.signals k
local notation "L" => ((aux k)*(aux k))
local notation "Q" => (modulus (FreeSet.index k))^(aux k * aux k)

abbrev signals := RadixDrift.inputs Q d (w*L)

noncomputable def difference (F : Input k → ProbComp Bool) :=
  |score (source k) F - score ($ᵗ (Input k)) F|

theorem finite (hr : Room k) (F : offer) :
    |TriangleWeak.gap k F - difference k (read k F)| ≤ WideCenter.cost k + fee + cost := by
  unfold TriangleWeak.gap difference
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_comm]
  refine (abs_sub_le _ 0 _).trans ?_
  rw [sub_zero,zero_sub,abs_neg,abs_sub_comm (score honest F),abs_sub_comm (score fair F)]
  exact add_le_add (real k hr F) (ideal k F)

theorem efficient (P : Polynomial ℕ) (F : offer)
    (hf : Mixture (StoredParity.Circuit.wires k) F (P.eval k)) :
    Mixture (signals k) (read k F) ((NativeTriangle.budget P).eval k) := by
  have hp : p = 2^w := by unfold modulus; rfl
  have hh : Builds (signals k) (pull (extract k) W) 0 := by
    have h₁ := WordPacking.cost (q := Q) («d» := d) hp le_rfl (layout k)
    have h₂ := h₁.subst RadixDrift.row
    unfold pull at h₂
    rw [Set.image_image] at h₂
    exact h₂
  rw [← zero_add ((NativeTriangle.budget P).eval k)]
  exact NativeCoupled.compose _ hh (IntervalTriangle.efficient k P _ hf)

end

section
local notation "regular" => OuterLWE.Secure FreeSet.index aux
abbrev Readers := ∀ i, Input i → ProbComp Bool

def Efficient (P : Polynomial ℕ) (G : Readers) :=
  ∀ i, Mixture (signals i) (G i) (P.eval i)

def Near (G : Readers) := negligible (fun i ↦ ENNReal.ofReal (difference i (G i)))
def Private := ∀ P G, Efficient P G → Near G

theorem compiled (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    DigitSlice.Secure noise F ↔ Near (fun i ↦ read i (F i)) := by
  rw [TriangleWeak.compiled hl P F hf,← TriangleWeak.amplified]
  apply ActiveSet.negligible_iff (negligible_ofReal_add (negligible_ofReal_add
    WideCenter.small SeedMenu.price_small) IntervalTriangle.small_cost)
  filter_upwards [OneProduct.ready] with i hi
  exact finite i hi (F i)

theorem full_iff (hl : regular) : Full ↔ ∀ (P : Polynomial ℕ) (F : Observers),
    Small F P → Near (fun i ↦ read i (F i)) :=
  ⟨fun h P F hf ↦ (compiled hl P F hf).mp (h P F hf),
    fun h P F hf ↦ (compiled hl P F hf).mpr (h P F hf)⟩

theorem family (hl : regular) (hp : Private) : Operational.Reusable noise ∧ Full := by
  refine ⟨Operational.interval_correct,(full_iff hl).mpr ?_⟩
  exact fun P F hf ↦ hp (NativeTriangle.budget P) _ (fun i ↦ efficient i P _ (hf i))

end

end FormalProof4FHE.LWE.GSWOneCircular.OneProduct
