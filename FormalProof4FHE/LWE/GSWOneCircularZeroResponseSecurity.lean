import FormalProof4FHE.LWE.GSWOneCircularZeroResponseCoupling

/-! # The full fresh game as a comparison of two mask laws -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ZeroResponse
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot)
open HelperEntropy (Projection Image Base Observation displacement charge)
open LeftoverHash (binarySubsetSum)
open PlantedMasks (pulse blend blend_energy)
open HelperEntropy (modulus_split expand perturb compressed padding)
open NativePublic (offset rowMask row_phase)
open Extrapolate (score)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse (support_mono)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open ProjectionFibers (opposite halves)
open HelperEntropy (force)
open SimultaneousKeys (seeds generate joint actual shift)
open OppositePlant (plant planted)
open StoredParity.Circuit.Correction.Affine.Lossy (flood)

/-! ## The two branches preserve their respective uniform secret marginals -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "pub" => publicSamples k
local notation "g" => native k

local notation "opp" => ProjectionFibers.opposite
local notation "Dtest" => ViewObserver k
local notation "testLaw" => NativeHints.translated k
local notation "realGame" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "zeroGame" => GSWOneCircular.zero (native k) N pub (fresh k)

noncomputable def shifted (s : Ks) (p : Fin N) (D : Dtest) :=
  𝔼 t ∈ opp s p, conditional k s t (adjustment k s p) D

noncomputable def base (t : Ks) (p : Fin N) (D : Dtest) :=
  𝔼 s ∈ opp t p, conditional k s t 0 D

theorem triangle {α : Type} [Fintype α] [Nonempty α]
    (F G H : α → ℝ) (δ ε : ℝ) (h : (𝔼 x, |F x - G x|) ≤ δ) (h' : ∀ x, |G x - H x| ≤ ε) :
    (𝔼 x, |F x - H x|) ≤ δ + ε := by
  rw [← Fintype.expect_const (ι := α) ε]
  refine le_trans ?_ (add_le_add h le_rfl)
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun x _ ↦ (abs_sub_le _ _ _).trans (add_le_add le_rfl (h' x))

theorem branches (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (p : Bits (dimension i) → Fin (dimension i))
        (D : Bits (dimension i) → ViewObserver i),
        (∀ s, Mixture (StoredParity.Circuit.wires i) (D s) (P.eval i)) →
        (𝔼 s, |score (actual i s) (D s) - shifted i s (p s) (D s)|) ≤ ε i ∧
        (𝔼 t, |score (NativeHints.translated i t 0) (D t) - base i t (p t) (D t)|) ≤ ε i := by
  obtain ⟨ε,hε,hh⟩ := NativeAux.transfer hl P
  refine ⟨_,negligible_ofReal_add hε paid_small,?_⟩
  filter_upwards [hh,Mini.Remix.smaller,OppositePlant.room] with i hi hk hr
  intro p D hD
  constructor
  · simp_rw [fun s ↦ SimultaneousKeys.actual_score i s (p s) (D s)]
    exact triangle _ _ _ _ _ (hi hk (fun s ↦ shift i s (p s)) D hD)
      fun s ↦ move i hk hr s (p s) (D s)
  exact triangle _ _ _ _ _ (hi hk (fun _ ↦ 0) D hD) fun s ↦ stay i hk hr s (p s) (D s)

noncomputable def game (p : Fin N) (u : Bool) (D : Dtest) :=
  𝔼 t, 𝔼 s ∈ opp t p, conditional k s t (if u then adjustment k s p else 0) D

theorem real_game (p : Fin N) (D : Dtest) : game k p true D = 𝔼 s, shifted k s p D := by
  simp only [game,ite_true,shifted]
  exact (OppositePlant.exchange p (fun s t ↦ conditional k s t (adjustment k s p) D)).symm

theorem zero_game (p : Fin N) (D : Dtest) : game k p false D = 𝔼 t, base k t p D := rfl

noncomputable def gap (p : Fin N) (D : Dtest) := |game k p true D - game k p false D|

theorem distance (p : Fin N) (D : Dtest) {ε : ℝ}
    (hr : (𝔼 s, |score (actual k s) D - shifted k s p D|) ≤ ε)
    (hz : (𝔼 t, |score (testLaw t 0) D - base k t p D|) ≤ ε) :
    |advantage g N pub (fresh k) D - gap k p D| ≤ ε + ε := by
  change |(|score realGame D - score zeroGame D|) - gap k p D| ≤ _
  rw [gap,source_eq,zero_eq,real_game,zero_game]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_comm,← Finset.expect_sub_distrib,← Finset.expect_sub_distrib]
  exact (abs_sub _ _).trans (add_le_add ((Finset.abs_expect_le _ _).trans hr)
    ((Finset.abs_expect_le _ _).trans hz))

end

/-! ## Reduction to translating one mask row while sampling genuine zero responses -/

section

variable (k : ℕ)

theorem reduction (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (p : Fin (dimension i)) (D : ViewObserver i),
        Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
        |advantage (native i) (dimension i) (publicSamples i) (fresh i) D - gap i p D| ≤ ε i := by
  obtain ⟨ε,hε,hh⟩ := branches hl P
  refine ⟨_,negligible_ofReal_add hε hε,?_⟩
  filter_upwards [hh] with i hi
  intro p D hD
  obtain ⟨ha,hb⟩ := hi (fun _ ↦ p) (fun _ ↦ D) (fun _ ↦ hD)
  exact distance i p D ha hb

abbrev Pivot := ∀ i, Fin (dimension i)

def first : Pivot := fun i ↦ ⟨0,by rw [dim_formula]; positivity⟩

def Secure (p : Pivot) : Prop :=
  ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
    negligible (fun i ↦ ENNReal.ofReal (gap i (p i) (D i)))

theorem circular_iff (hl : Hard dimension) (p : Pivot) : Circular ↔ Secure p := by
  constructor
  · intro hc P D hD
    obtain ⟨ε,hε,hh⟩ := reduction hl P
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hε (hc P D hD))
    filter_upwards [hh] with i hi
    have hx := hi (p i) (D i) (hD i)
    rw [abs_sub_comm] at hx
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp (abs_le.mp hx).2)
  intro hs P D hD
  obtain ⟨ε,hε,hh⟩ := reduction hl P
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hε (hs P D hD))
  filter_upwards [hh] with i hi
  exact ENNReal.ofReal_le_ofReal
    (sub_le_iff_le_add.mp (abs_le.mp (hi (p i) (D i) (hD i))).2)

theorem first_iff (hl : Hard dimension) : Circular ↔ Secure first :=
  circular_iff hl first

end

end FormalProof4FHE.LWE.GSWOneCircular.ZeroResponse
