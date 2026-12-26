import FormalProof4FHE.LWE.GSWOneCircularParityGridEquivalence

/-! # Joint access to two or three whole levels of the fresh GSW key -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.ParityGrid
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)
open NativeXor (Fits val)
open NativeBalance (sign sign_sq sign_xor walk)
open NativeShort (ratio)
open Parity (combine flipBy)

/-! ## Simultaneous access to the upper levels and extended response prefixes -/

section

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open NativeHints (reference address relevant expose upperPart body observeBody penalty)
open NativeCarry (shift each even_weight cancel)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (observe blank levelRow Index gadgetBlock)
open GSWQuadraticPreimageGSW
open NativeShort (price)
open NativeHints (translated translate_body as_message)

variable (k : ℕ)
local notation "N" => dimension k
local notation "RingK" => ZMod (modulus k)
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "T" => (@Finset.univ (Fin (dimension k)) _)
variable {d a : ℕ} (ι : Layout (dimension k) d (a+2))

/-- The response through its gadget bit and a further a digits. -/
def through (a : ℕ) (b : Body) (i j : Fin N) (ℓ : Fin Wg) :=
  (b (levelRow k (i,j.succ) ℓ)).val % 2^(ℓ.val+a+1)

theorem top_eq (b : Body) (i j : Fin N) (ℓ : Fin Wg) (h : width k ≤ ℓ.val+a+1) :
    through k a b i j ℓ = (b (levelRow k (i,j.succ) ℓ)).val := by
  apply Nat.mod_eq_of_lt
  have hw : modulus k ≤ 2^(ℓ.val+a+1) := by
    exact (show modulus k = 2^width k by unfold modulus; rfl).le.trans
      (Nat.pow_le_pow_right (by decide) h)
  exact (ZMod.val_lt _).trans_le hw

theorem low (ℓ : Fin Wg) (x y : RingK) :
    (x + -((2:RingK)^ℓ.val)*(2*(2^a*y))).val % 2^(ℓ.val+a+1) = x.val % 2^(ℓ.val+a+1) := by
  rw [show -((2:RingK)^ℓ.val)*(2*(2^a*y)) = -((2:RingK)^(ℓ.val+a))*(2*y) by rw [pow_add]; ring]
  rcases lt_or_ge (ℓ.val+a) (width k) with h|h
  · exact NativeCarry.low k ⟨ℓ.val+a,h⟩ x y
  have hz : (2:RingK)^width k = 0 := by
    rw [show (2:RingK) = ↑(2:ℕ) by simp,← Nat.cast_pow]
    rw [← show modulus k = 2^width k by unfold modulus; rfl]
    exact ZMod.natCast_self (modulus k)
  have he : (2:RingK)^(ℓ.val+a) = 0 := by
    rw [← Nat.add_sub_of_le h,pow_add,hz,zero_mul]
  rw [he,neg_zero,zero_mul,add_zero]

theorem through_add (l s : Ks) (b : Body) :
    through k a (b + shift k T (turn k ι l s)) = through k a b := by
  funext i j ℓ
  unfold through
  erw [Pi.add_apply,NativeCarry.pair]
  split
  · exact low k ℓ _ _
  rw [add_zero]

def Reads (a : ℕ) (f : ViewObserver k) :=
  ∀ (A : Mask) (u v : Body), expose k T u = expose k T v → through k a u = through k a v →
    f (save (A,u)) = f (save (A,v))

theorem unchanged (f : ViewObserver k) (hf : Reads k a f) (A : Mask) (b : Body)
    (l s : Ks) : f (save (A,b + shift k T (turn k ι l s))) = f (save (A,b)) := by
  refine hf A _ _ ?_ (through_add k ι l s b)
  rw [NativeHints.expose_add,cancel k T _ (turn_symm k ι l s),add_zero]

theorem invisible (f : ViewObserver k) (hf : Reads k a f) (l s : Ks) (v : Body) :
    observeBody k f s (v + shift k T (turn k ι l s)) = observeBody k f s v := by
  rw [NativeHints.body_formula,NativeHints.body_formula]
  apply Finset.expect_congr rfl
  intro A _
  rw [NativeHints.trial,NativeHints.trial,PartialSearch.event,PartialSearch.event]
  apply congrArg (expectation _)
  funext e
  rw [← add_assoc,add_right_comm _ (shift k T (turn k ι l s))]
  simp only [unchanged k ι f hf A _ l s]

theorem vanish (f : ViewObserver k) (hf : Reads k a f) : gap k ι f = 0 := by
  simp [gap,residual,invisible k ι f hf]

end

/-! ## Fresh-key security for observers of the highest two or three levels -/

section

open PrecisionGates (twoWidths twoWidths_fits)
open Operational (Reusable Through)

theorem family {a : ℕ} (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i) (hl : Hard dims)
    (hp : Suitable a dims) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i) (hf : Small f P)
    (h : ∀ᶠ i in atTop, Reads i a (f i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  apply (iff_gap dims hd hl hp P f hf (fun i ↦ place i a)).mpr
  refine negligible_of_eventuallyLE ?_ negligible_zero
  filter_upwards [h] with i hi
  simp [vanish i (place i a) (f i) hi]

/-- All masks, the exposed words, and the lowest ℓ+2 digits of each response. -/
theorem two_levels (hl : Hard cubic) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) (h : ∀ᶠ i in atTop, Reads i 1 (f i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) :=
  family cubic fits hl cubic_room P f hf h

/-- Includes all three highest levels of every ordered pair at once. -/
theorem three_levels (hl : Hard twoWidths) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) (h : ∀ᶠ i in atTop, Reads i 2 (f i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) :=
  family twoWidths twoWidths_fits hl twoWidths_room P f hf h

theorem combined (hl : Hard twoWidths) :
    Reusable fresh ∧ Through fresh 14 ∧
    ∀ (P : Polynomial ℕ) (f : ∀ i, ViewObserver i), Small f P → (∀ᶠ i in atTop, Reads i 2 (f i)) →
      negligible (fun i ↦ ENNReal.ofReal
        (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  obtain ⟨hr,ht⟩ := PrecisionGates.twoWidths_family hl
  exact ⟨hr,ht,three_levels hl⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.ParityGrid
