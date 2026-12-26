import FormalProof4FHE.LWE.GSWOneCircularIntervalDepthConditional

/-! # Fresh keys determined up to a subpolynomial number of bits -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalDepth
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix
  (atRoot grows poly_mono)
open NativeBlock (Price)
open IntervalCover (noise)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

/-! ## One subpolynomial omission for all polynomial observers -/

section

open NativeTag (OnMasks Reads project disclose)

theorem of_price {D : ℕ → ℕ} (hp : Priced D)
    (P J : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : ∀ᶠ i in atTop, OnMasks i (f i) (P.eval i))
    (ha : ∀ᶠ i in atTop, ∃ (Z : Finset (Fin (dimension i))) (a : ℕ),
      2*D i ≤ Z.card ∧ 2^a ≤ J.eval i ∧ Reads i Z a (f i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (noise i) (f i))) := by
  obtain ⟨ε,hε,h⟩ := hp (queryPoly (NativeFixedBody.budget P)) J
  have he : negligible (fun i ↦ ENNReal.ofReal ((dimension i:ℝ)*ε i)) := by
    simpa only [size_eq] using scaled size hε
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add he he)
  filter_upwards [ha,h,hf] with i hi hi' fi
  obtain ⟨Z,a,hZ,hm,hr⟩ := hi
  have hB := NativeTag.block i Z hZ hm _ hr
  have hx := mean i (noise i) P hi'.2 hi'.1 _ fi _ _ hB
  have hy := mean i (noise i) P hi'.2 hi'.1 _ fi _ _ (NativeTag.zero_local i _ _ _ hB)
  exact ENNReal.ofReal_le_ofReal ((comparison i (noise i) _).trans (add_le_add hx hy))

/-- All masks and all projected responses, with extra response leakage.
The choice of block is independent of the observer and its budget. -/
def Protected (U : ∀ i, Finset (Fin (dimension i))) :=
  ∀ (P J : Polynomial ℕ) (a : ℕ → ℕ),
    (∀ᶠ i in atTop, 2^(a i) ≤ J.eval i) →
    ∀ (leak : ∀ i, Correction.Affine.Body i → Bits (a i))
      (g : ∀ i, Correction.Affine.Body i → Bits (a i) → ViewObserver i),
      (∀ᶠ i in atTop, ∀ b t, Mixture (StoredParity.Circuit.wires i) (g i b t) (P.eval i)) →
        negligible (fun i ↦ ENNReal.ofReal
          (advantage (native i) (dimension i) (publicSamples i) (noise i)
            (disclose i (U i) (leak i) (g i))))

theorem protect {D : ℕ → ℕ} (hp : Priced D)
    (U : ∀ i, Finset (Fin (dimension i))) (hU : ∀ᶠ i in atTop, 2*D i ≤ (U i).card) :
    Protected U := by
  intro P J a ha leak g hg
  apply of_price hp P J
  · filter_upwards [hg] with i hi
    intro x
    let z := project i (U i) x
    refine ⟨_,z,hi z (leak i x),?_⟩
    funext A
    simp only [NativeSketch.centered,NativeFixedBody.uniform,NativeTag.disclose_response,z]
  filter_upwards [ha,hU] with i hi he
  refine ⟨U i,a i,he,hi,leak i,?_⟩
  intro x y h h' A
  rw [NativeTag.disclose_response,NativeTag.disclose_response,h,h']

/-- A single projection, with no prescribed rate of growth. -/
theorem subpolynomial (hl : Hard dimension) :
    ∃ U : ∀ i, Finset (Fin (dimension i)), Protected U ∧
      Tendsto (fun i ↦ (U i).card) atTop atTop ∧
      ∀ b : ℕ, ∀ᶠ i in atTop, (U i).card ^ b ≤ i := by
  obtain ⟨D,h⟩ := growing hl
  let U := fun i ↦ Finset.univ.map (Fin.castLEEmb (Nat.min_le_right (2*D i) (dimension i)))
  have hu : ∀ᶠ i in atTop, (U i).card = 2*D i := by
    filter_upwards [h.small 1] with i hi
    rw [pow_one] at hi
    have ht : 2*D i ≤ dimension i := by
      rw [Correction.Worst.Padding.dim_formula]
      have := Nat.le_self_pow (by decide : 5 ≠ 0) (i+1)
      omega
    unfold U
    rw [Finset.card_map,Finset.card_univ,Fintype.card_fin,min_eq_left ht]
  refine ⟨U,protect h.priced U (hu.mono fun _ hi ↦ hi.ge),?_,?_⟩
  · refine tendsto_atTop_mono' _ ?_ h.grows
    filter_upwards [hu] with i hi
    change D i ≤ (U i).card
    omega
  intro b
  filter_upwards [hu,h.small b] with i hi hb
  rw [hi]
  exact hb

end

/-! ## A projection omitting fewer bits than any prescribed fixed power -/

section

variable (t k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "Body" => Correction.Affine.Body k
local notation "Pos" => Fin (dimension k)

local notation "D" => d (idx (t+1) k)

open NativeTag (OnMasks Reads project disclose)

def first : Finset Pos :=
  Finset.univ.map (Fin.castLEEmb (Nat.min_le_right (2*D) N))

theorem first_card (hd : ∀ i, d i ≤ dimension i) :
    ∀ᶠ i in atTop, (first t i d).card = 2*d (idx (t+1) i) := by
  filter_upwards [NativeTag.first_card,grows.eventually (below t)] with i hi ht
  have hx := Finset.card_le_univ (NativeTag.first i)
  rw [Fintype.card_fin,hi] at hx
  have h : d (idx (t+1) i) ≤ dimension (atRoot i) := by
    refine (hd _).trans ?_
    simpa only [size_eq,idx] using poly_mono size ht
  rw [first,Finset.card_map,Finset.card_univ,Fintype.card_fin,min_eq_left (by omega)]

theorem secure (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P J : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : ∀ᶠ i in atTop, OnMasks i (f i) (P.eval i))
    (ha : ∀ᶠ i in atTop, ∃ (Z : Finset (Fin (dimension i))) (a : ℕ),
      2*d (idx (t+1) i) ≤ Z.card ∧ 2^a ≤ J.eval i ∧ Reads i Z a (f i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (noise i) (f i))) := by
  exact of_price («D» := fun i ↦ d (idx (t+1) i)) (pricing (t+1) d hd hl) P J f hf ha

theorem projected (hl : Hard dimension) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (noise i)
        (NativeTag.read i (first t i dimension) (fun _ ↦ f i)))) := by
  apply secure t dimension (fun _ ↦ le_rfl) hl P 1
  · filter_upwards with i
    intro x
    refine ⟨_,project i (first t i dimension) x,hf i,?_⟩
    funext A
    simp only [NativeSketch.centered,NativeFixedBody.uniform,NativeTag.read_response]
  filter_upwards [first_card t dimension (fun _ ↦ le_rfl)] with i hi
  refine ⟨first t i dimension,0,hi.ge,by simp,fun _ _ ↦ false,?_⟩
  intro x y he _ A
  rw [NativeTag.read_response,NativeTag.read_response,he]

theorem extra (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P J : Polynomial ℕ) (a : ℕ → ℕ)
    (ha : ∀ᶠ i in atTop, 2^(a i) ≤ J.eval i)
    (leak : ∀ i, Correction.Affine.Body i → Bits (a i))
    (g : ∀ i, Correction.Affine.Body i → Bits (a i) → ViewObserver i)
    (hg : ∀ᶠ i in atTop, ∀ b t, Mixture (StoredParity.Circuit.wires i) (g i b t) (P.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (noise i)
        (disclose i (first t i d) (leak i) (g i)))) := by
  exact protect («D» := fun i ↦ d (idx (t+1) i)) (pricing (t+1) d hd hl)
    (fun i ↦ first t i d) ((first_card t d hd).mono fun _ hi ↦ hi.ge) P J a ha leak g hg

theorem count_bound (b : ℕ) :
    ∀ᶠ i in atTop, (first (5*b) i dimension).card ^ b ≤ i := by
  have h : 5*b < 2^(5*b+1) := (Nat.lt_succ_self _).trans Nat.lt_two_pow_self
  filter_upwards [first_card (5*b) dimension (fun _ ↦ le_rfl),few (5*b+1) b h] with i hi he
  rw [hi]
  exact he

end

end FormalProof4FHE.LWE.GSWOneCircular.IntervalDepth
