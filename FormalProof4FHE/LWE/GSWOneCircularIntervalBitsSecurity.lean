import FormalProof4FHE.LWE.GSWOneCircularIntervalBitsAccess

/-! # Security with a subpolynomial number of raw bits omitted -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalBits
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open GSWQuadraticPreimageGSW
open NativeParity (offset offset_run)
open NativePatch (patch)
open NativeHints (address response)
open NativeInterior (outside outside_offset)
open NativeBlock (Price)
open IntervalCover (radiusAt noise)
open IntervalDepth (law observe)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

/-! ## A fixed block and a subpolynomial bound on raw omissions -/

section

def Secure (f : ∀ i, ViewObserver i) :=
  negligible (fun i ↦ ENNReal.ofReal
    (advantage (native i) (dimension i) (publicSamples i) (noise i) (f i)))

theorem family {D : ℕ → ℕ} (hp : IntervalDepth.Priced D) (P : Polynomial ℕ)
    (f : ∀ i, ViewObserver i) (hf : Small f P)
    (ha : ∀ᶠ i in atTop, ∃ T : Finset (Fin (dimension i)),
      D i ≤ T.card ∧ Pieces i T (band i) (out i (f i))) :
    Secure f := by
  obtain ⟨ε,hε,h⟩ := hp (queryPoly P) 1
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (negligible_ofReal_add loss_small hε) hε)
  filter_upwards [h,ha] with i hi hu
  rw [Polynomial.eval_one] at hi
  obtain ⟨T,ht,hr⟩ := hu
  exact ENNReal.ofReal_le_ofReal (finite i T (band i) P hi.2 hi.1 _ (hf i) ht hr)

/-- All polynomial gate counts, allowing different unread bits at each leaf. -/
def Safe (U : ∀ i, Finset (Fin (dimension i))) :=
  ∀ (P : Polynomial ℕ) (f : ∀ i, ViewObserver i), Small f P →
    (∀ᶠ i in atTop, Adaptive i (U i) (band i) (out i (f i))) → Secure f

def Subpoly (U : ∀ i, Finset (Fin (dimension i))) :=
  ∀ b : ℕ, ∀ᶠ i in atTop, (((U i).card * band i)^2)^b ≤ i

theorem protect {D : ℕ → ℕ} (hp : IntervalDepth.Priced D)
    (U : ∀ i, Finset (Fin (dimension i))) (hU : ∀ᶠ i in atTop, D i ≤ (U i).card) :
    Safe U := by
  intro P f hf ha
  apply family hp P f hf
  filter_upwards [hU,ha] with i hi hu
  exact ⟨U i,hi,pieces i (U i) (band i) _ hu⟩

theorem subpolynomial (hl : Hard dimension) :
    ∃ U : ∀ i, Finset (Fin (dimension i)), Safe U ∧ Subpoly U ∧
      Tendsto (fun i ↦ (U i).card) atTop atTop := by
  obtain ⟨D,h⟩ := IntervalDepth.growing hl
  let U := fun i ↦ Finset.univ.map (Fin.castLEEmb (Nat.min_le_right (D i) (dimension i)))
  have hu : ∀ᶠ i in atTop, (U i).card = D i := by
    filter_upwards [h.small 1] with i hi
    rw [pow_one] at hi
    have ht : D i ≤ dimension i := by
      rw [Correction.Worst.Padding.dim_formula]
      have := Nat.le_self_pow (by decide : 5 ≠ 0) (i+1)
      omega
    unfold U
    rw [Finset.card_map,Finset.card_univ,Fintype.card_fin,min_eq_left ht]
  refine ⟨U,protect h.priced U (hu.mono fun _ hi ↦ hi.ge),?_,?_⟩
  · intro b
    filter_upwards [hu,h.small (4*b),band_small (4*b)] with i hi hb ht
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [hi,← pow_mul,← pow_mul,mul_pow,show 2*(b*2)=4*b by ring,sq i]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega : D i ≤ 2*D i) _).trans hb) ht
  · exact tendsto_atTop_mono' _ (hu.mono fun _ hi ↦ hi.ge) h.grows

end

/-! ## Explicit unaltered views with a prescribed omission bound -/

section

/-- One bit per relevant digit can be assigned independently of the other digits. -/
theorem Safe.choice {U : ∀ i, Finset (Fin (dimension i))} (hs : Safe U)
    (r : ∀ i, Fin (dimension i) → Fin (dimension i) → Fin (width i) →
      Fin (width i) → Option (Fin (dimension i)))
    (hr : ∀ᶠ i in atTop, Choices i (r i))
    (P : Polynomial ℕ) (f : ∀ i, ViewObserver i) (hf : Small f P)
    (ha : ∀ᶠ i in atTop, Omits i (positions i (U i) (band i) (r i)) (out i (f i))) :
    Secure f := by
  apply hs P f hf
  filter_upwards [hr,ha] with i hi ht
  exact by_choice i (U i) (band i) (r i) hi _ ht

theorem Subpoly.card {U : ∀ i, Finset (Fin (dimension i))} (hs : Subpoly U)
    (b : ℕ) : ∀ᶠ i in atTop, ∀ r, (positions i (U i) (band i) r).card ^ b ≤ i := by
  filter_upwards [hs b] with i hi
  exact fun r ↦ (Nat.pow_le_pow_left (positions_card i (U i) (band i) r) _).trans hi

/-- An explicit choice of the block for any prescribed inverse exponent. -/
theorem explicit (hl : Hard dimension) (b : ℕ) :
    Safe (fun i ↦ IntervalDepth.first (5*(4*b)) i dimension) ∧
    ∀ᶠ i in atTop, ∀ r,
      (positions i (IntervalDepth.first (5*(4*b)) i dimension) (band i) r).card ^ b ≤ i := by
  constructor
  · have hp : IntervalDepth.Priced (fun i ↦ dimension (IntervalDepth.idx (5*(4*b)+1) i)) :=
      IntervalDepth.pricing _ dimension (fun _ ↦ le_rfl) hl
    apply protect hp
    filter_upwards [IntervalDepth.first_card (5*(4*b)) dimension (fun _ ↦ le_rfl)] with i hi
    rw [hi]
    omega
  filter_upwards [IntervalDepth.count_bound (4*b),band_small (4*b)] with i hi ht
  intro r
  refine (Nat.pow_le_pow_left (positions_card i _ _ r) _).trans ?_
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_pow,show 2*(b*2)=4*b by ring,sq i]
  exact Nat.mul_le_mul hi ht

end

end FormalProof4FHE.LWE.GSWOneCircular.IntervalBits
