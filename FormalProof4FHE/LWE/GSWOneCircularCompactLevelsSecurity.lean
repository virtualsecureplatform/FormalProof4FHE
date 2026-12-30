import FormalProof4FHE.LWE.GSWOneCircularCompactLevelsCorrections

/-! # Stored GSW security with the parity code indexed by subsets -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CompactLevels
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds

open FreeSet (aux)
open DigitSlice (Observers)
open IntervalCover (noise)
open Tangent.Clique.Direct.Reorder.Block.Fixed

open CompactParity (Slots encode)
open IntervalBits (band)
open IntervalFifteen (price)

section
variable (k : ℕ)
local notation "W" => width k
local notation "Pos" => Fin (dimension k)
local notation "Ks" => Bits (dimension k)
local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "O" => ViewObserver k
local notation "adj" => IntervalDepth.observe k (IntervalCover.noise k)
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (IntervalCover.noise k)
local notation "wire" => StoredParity.Circuit.wires k
local notation "pen" => IntervalBits.loss k (IntervalBits.band k)
variable {d a : ℕ} (ι : Slots d (a+2) ↪ Fin (dimension k)) (T : Finset (Fin (dimension k)))
local notation "Seed" => Bits d

/-- A label partitions each translate of the code. Within a part, the
remaining change can be replaced by a single affine function of the key. -/
def Restores (b : ℕ) (f : O) :=
  ∀ l : Ks, ∃ (tag : Seed → Fin (2^b)) (A : Fin (2^b) → Mask) (v : Fin (2^b) → Y),
    ∀ x, let s := encode ι l x
    adj f s (proxy k ι T l s + delta k ι T l s) =
      adj f s (proxy k ι T l s + binaryEmbed s ᵥ* A (tag x) + v (tag x))

theorem trivial_label (b : ℕ) {f : O} (hf : Restricted k ι T f) : Restores k ι T b f := by
  intro l
  refine ⟨fun _ ↦ 0,0,0,fun x ↦ ?_⟩
  simp [invariant k ι T f hf]

theorem unchanged (hT : Inside k ι T) (l : Ks) (x : Seed) (i : Pos) (hi : i ∉ T) :
    encode ι l x i = l i := by
  apply CompactParity.untouched ι l _ ⟨x,rfl⟩ i
  exact fun ⟨p,hp⟩ ↦ hi (hp ▸ hT p)

variable {P : Polynomial ℕ} {ε : ℝ}
variable (hc : ∀ f : StoredParity.Circuit.View k → Bool,
  Builds (StoredParity.Circuit.wires k) {f} (P.eval k) →
    OuterLWE.Close k (noise k) (fun X ↦ pure (f X)) (aux k) ε)

include hc in
theorem translated (hk : band k < W) (hT : Inside k ι T)
    {b : ℕ} (hb : SeedBudget.Enough k T.card d b)
    (f : O) (hf : Mixture wire f (P.eval k)) (hr : Restores k ι T b f) (l : Ks) :
    (𝔼 x, let s := encode ι l x
      |adj f s (proxy k ι T l s + delta k ι T l s) - adj f s 0|) ≤ price k ε + price k ε := by
  obtain ⟨tag,A,v,ha⟩ := hr l
  obtain ⟨B,u,hu⟩ := affine k ι T hk l
  have he := SeedBudget.energy k (encode ι l) (CompactParity.injective ι (by omega) l)
    tag (Fintype.card_fin _).le T l (unchanged k ι T hT l) hb
  have ht := SeedBudget.compare k (encode ι l) tag he hc f hf
    (fun x ↦ proxy k ι T l (encode ι l x) + binaryEmbed (encode ι l x) ᵥ* A (tag x) + v (tag x))
  refine le_trans (le_of_eq ?_) (ht ⟨fun t ↦ B + A t,fun t ↦ u + v t,?_⟩)
  · refine Finset.expect_congr rfl fun x _ ↦ ?_
    exact congrArg (fun y : ℝ ↦ |y - adj f (encode ι l x) 0|) (ha x)
  intro x
  rw [hu _ ⟨x,rfl⟩,vecMul_add,add_right_comm _ u _,add_assoc]

include hc in
theorem finite (hk : band k < W) (hT : Inside k ι T)
    {b : ℕ} (hb : SeedBudget.Enough k T.card d b)
    (f : O) (hf : Mixture wire f (P.eval k)) (hr : Restores k ι T b f) :
    adv f ≤ pen + (price k ε + price k ε) := by
  rw [IntervalGrid.advantage_eq,CompactParity.uniform ι]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun l _ ↦ ?_)
  refine (Finset.abs_expect_le _ _).trans ?_
  refine le_trans ?_ (add_le_add le_rfl (translated k ι T hc hk hT hb f hf hr l))
  rw [← Finset.expect_const (ι := Seed) Finset.univ_nonempty pen,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun x _ ↦ ?_
  rw [phases k ι T hT l _ ⟨x,rfl⟩]
  exact (abs_sub_le _ _ _).trans
    (add_le_add (IntervalBits.erase k T (band k) f _ _) le_rfl)

end

def Within (k : ℕ) (f : ViewObserver k) :=
  ∃ (d a b : ℕ) (ι : Slots d (a+2) ↪ Fin (dimension k)) (T : Finset (Fin (dimension k))),
    Inside k ι T ∧ SeedBudget.Enough k T.card d b ∧ Restores k ι T b f

theorem uniform (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ f : ViewObserver i, Mixture (wires i) f (P.eval i) →
        Within i f →
        advantage (native i) (dimension i) (publicSamples i) (noise i) f ≤ ε i := by
  obtain ⟨δ,hd,hu⟩ := OuterLWE.family hl P
  have he := IntervalFifteen.price_small hd
  refine ⟨_,negligible_ofReal_add IntervalBits.loss_small (negligible_ofReal_add he he),?_⟩
  filter_upwards [IntervalBits.band_small 1] with k hk
  rw [pow_one] at hk
  have hh : band k < width k := by
    unfold width scale
    nlinarith
  rintro f hf ⟨_,_,_,ι,T,hT,hb,hr⟩
  exact finite k ι T (hu k) hh hT hb f hf hr

theorem secure (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (F : Observers) (hf : Small F P) (hr : ∀ᶠ i in atTop, Within i (F i)) :
    DigitSlice.Secure noise F := by
  obtain ⟨ε,hε,h⟩ := uniform hl P
  refine negligible_of_eventuallyLE ?_ hε
  filter_upwards [hr,h] with i hi he
  exact ENNReal.ofReal_le_ofReal (he _ (hf i) hi)

theorem family (hl : OuterLWE.Secure FreeSet.index aux) :
    Operational.Reusable noise ∧
    ∀ (P : Polynomial ℕ) (F : Observers), Small F P → (∀ᶠ i in atTop, Within i (F i)) →
      DigitSlice.Secure noise F :=
  ⟨Operational.interval_correct,secure hl⟩

end FormalProof4FHE.LWE.GSWOneCircular.CompactLevels
