import FormalProof4FHE.LWE.GSWOneCircularPadDisclosureGame

/-! # Polynomial readers selected by a partial pad -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PadDisclosure
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux)

open LabeledProjection (Simulates)

open Tangent.Clique.Direct

open StoredPad (pad Allows)

/-! ## Security with adaptive choice of the pad record after fixing a message -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "fee" => IntervalFifteen.price k
local notation "regular" => OuterLWE.Secure FreeSet.index aux
local notation "Joint" => Finset (Fin (dimension k)) → ViewObserver k

noncomputable def revealed (D : Ks → Joint) :=
  |(𝔼 x, exposed k x (D x)) - 𝔼 x, hidden k x (D x)|

theorem forget (D : Joint) : StoredPad.gap k D = revealed k (fun _ ↦ D) := by
  unfold StoredPad.gap revealed exposed hidden StoredPad.blind
  rw [StoredPad.actual]
  rw [Finset.expect_comm]
  conv_lhs => arg 1; rhs; rw [Finset.expect_comm]

theorem bound (hi : BodyLabels.reserve k ≤ N) (D : Ks → Joint) (h : ∀ x, FitsImage k (D x))
    {ε : ℝ} (hc : ∀ x T, Simulates k (D x T) ε) : revealed k D ≤ fee ε + fee ε := by
  rw [revealed,← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun x _ ↦
    compare k hi x _ (h x) (hc x))

end

section
local notation "regular" => OuterLWE.Secure FreeSet.index aux

abbrev Readers := ∀ i, Bits (dimension i) → Finset (Fin (dimension i)) → ViewObserver i

theorem fixed (hl : regular) (P : Polynomial ℕ) (D : StoredPad.Tests)
    (hd : StoredPad.Admissible P D) (h : ∀ᶠ i in atTop, FitsImage i (D i))
    (x : ∀ i, Bits (dimension i)) :
    negligible (fun i ↦ ENNReal.ofReal (distance i (x i) (D i))) := by
  obtain ⟨ε,hn,hc⟩ := LabeledProjection.family hl P
  have he := IntervalFifteen.price_small hn
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add he he)
  filter_upwards [BodyLabels.fits_eventually,h] with i hi hh
  exact ENNReal.ofReal_le_ofReal (compare i hi _ _ hh (fun T ↦ hc i _ (hd i T)))

theorem plaintext (hl : regular) (P : Polynomial ℕ) (D : Readers)
    (hd : ∀ i x, StoredPad.Fits i (D i x) (P.eval i)) (h : ∀ᶠ i in atTop, ∀ x, FitsImage i (D i x)) :
    negligible (fun i ↦ ENNReal.ofReal (revealed i (D i))) := by
  obtain ⟨ε,hn,hc⟩ := LabeledProjection.family hl P
  have he := IntervalFifteen.price_small hn
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add he he)
  filter_upwards [BodyLabels.fits_eventually,h] with i hi hh
  exact ENNReal.ofReal_le_ofReal (bound i hi _ hh (fun x T ↦ hc i _ (hd i x T)))

theorem near (hl : regular) (P : Polynomial ℕ) (D : StoredPad.Tests)
    (hd : StoredPad.Admissible P D) (h : ∀ᶠ i in atTop, FitsImage i (D i)) :
    StoredPad.Near D := by
  unfold StoredPad.Near
  simp only [forget]
  exact plaintext hl P (fun i _ ↦ D i) (fun i _ ↦ hd i) (h.mono fun _ hh _ ↦ hh)

def Few (F : Observers) := ∀ᶠ i in atTop, FitsImage i (StoredPad.read i (F i))

theorem secure (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (h : Few F) : DigitSlice.Secure noise F :=
  (StoredPad.compiled hl P F hf).mpr
    (near hl (NativeFlip.cost P) _ (fun i ↦ StoredPad.build i P (hf i)) h)

theorem family (hl : regular) :
    Operational.Reusable noise ∧
      ∀ (P : Polynomial ℕ) (F : Observers), Small F P → Few F → DigitSlice.Secure noise F :=
  ⟨Operational.interval_correct,secure hl⟩

end

/-! ## Counting the readers selected by pads modulo a set of periods -/

section

open scoped symmDiff

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "d" => aux k
local notation "w" => width (FreeSet.index k)
local notation "Rows" => Finset (Fin (dimension k))
local notation "Joint" => Finset (Fin (dimension k)) → ViewObserver k

def Periods (D : Joint) (H : Finset Rows) := ∀ U ∈ H, ∀ T, D (T ∆ U) = D T

theorem count_image (D : Joint) (H : Finset Rows) (hp : Periods k D H) :
    (Finset.univ.image D).card * H.card ≤ 2^N := by
  let S := Finset.univ.image D
  have hl (y : S) : ∃ T, D T = y.val := by
    obtain ⟨T,_,he⟩ := Finset.mem_image.mp y.property
    exact ⟨T,he⟩
  choose t ht using hl
  let f : S × H → Rows := fun p ↦ t p.1 ∆ p.2.val
  have hf : Function.Injective f := by
    rintro ⟨x,u⟩ ⟨y,v⟩ (e : t x ∆ u.val = t y ∆ v.val)
    have he := congrArg D e
    rw [hp _ u.property,hp _ v.property,ht,ht] at he
    have hy := Subtype.ext he
    subst y
    have hu := congrArg (fun U ↦ t x ∆ U) e
    simp only [symmDiff_symmDiff_cancel_left] at hu
    rw [show u = v from Subtype.ext hu]
  simpa only [S,Fintype.card_prod,Fintype.card_coe,Fintype.card_finset,Fintype.card_fin]
    using Fintype.card_le_of_injective _ hf

theorem fits (D : Joint) (H : Finset Rows) (hp : Periods k D H)
    (h : (N+1)^d * 2^(2*w) ≤ H.card) : FitsImage k D := by
  unfold FitsImage Allows BodyLabels.Room
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left _ h).trans (count_image k D H hp)

end

theorem symmetry (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ) (F : Observers)
    (hf : Small F P) (h : ∀ᶠ i in atTop, ∃ H, Periods i (StoredPad.read i (F i)) H ∧
      (dimension i + 1)^aux i * 2^(2*width (FreeSet.index i)) ≤ H.card) :
    DigitSlice.Secure noise F := by
  apply secure hl P F hf
  filter_upwards [h] with i hi
  obtain ⟨H,hp,hn⟩ := hi
  exact fits i _ H hp hn

end

end FormalProof4FHE.LWE.GSWOneCircular.PadDisclosure
