import FormalProof4FHE.LWE.GSWOneCircularSparseSignsProjection

/-! # Security for independent public shifts on a small set of positions -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SparseSigns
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
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux)
open PrecisionBudget (span)
open NativeTriangle (budget)

open SparseClique (shift)
open FreshSphere (flip)
open FreeSet (amount)
open LabeledProjection (Simulates)
open IntervalDepth (observe)
open NativeParity (offset)

/-! ## High signed response offsets under ordinary binary LWE -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "µ" => noise k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Ks" => Bits (dimension k)
local notation "Sgn" => Bits (dimension k) → Finset (Fin (dimension k)) → Bits (dimension k)
local notation "toll" => IntervalBits.loss k (width (FreeSet.index k))
local notation "fee" => IntervalFifteen.price k

noncomputable def high (s a₀ : Ks) (A : Rows) (z : Y) (D : offer) :=
  |observe k µ D s (sig s + IntervalOrder.change k A a₀ + z) - score fair D|

theorem smooth (s a₀ : Ks) (A : Rows) (z : Y) (D : offer) :
    high k s a₀ A z D ≤ gap k s a₀ A z D + toll := by
  rw [high,add_comm (gap k s a₀ A z D)]
  refine (abs_sub_le _ (observe k µ D s (sig s - shift k a₀ A + z)) _).trans
    (add_le_add ?_ (le_refl (gap k s a₀ A z D)))
  rw [abs_sub_comm]
  have he : sig s - shift k a₀ A + z =
      sig s + IntervalOrder.change k A a₀ + z + IntervalOrder.small k A a₀ := by
    unfold IntervalOrder.small
    abel
  rw [he]
  rw [IntervalBits.formula,IntervalBits.formula]
  apply PlantedMasks.uniform_bound
  intro X
  unfold IntervalBits.trial
  rw [← add_assoc (binaryEmbed s ᵥ* X)]
  exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    (Affine.Lossy.flood _ _ _ _ _ (IntervalOrder.low k A a₀)
      (fun y ↦ D (storeTranscript g (n := N) (p := pub) (X,y))))

/-- The test can be chosen after revealing a flipped copy of the key and
a label of the pair of key and set. The extra response offset is optional. -/
def Bound (b : ℕ) (ε : ℝ) :=
  ∀ {T : Finset Rows} [Nonempty T] {J : Type} [Fintype J] {h : ℕ},
  Room k T h (Fintype.card J) →
  ∀ (signs : Sgn) (tag : Ks → Rows → J) (z : Ks → J → Y) (F : Ks → J → offer),
    (∀ t j, Mixture wire (F t j) b) →
      (𝔼 A : T, 𝔼 s, high k s (signs s A.val) A.val (z (flip s A.val) (tag s A.val))
        (F (flip s A.val) (tag s A.val))) ≤ ε

theorem finite {b : ℕ} {ε : ℝ} (hc : ∀ F : offer, Mixture wire F b → Simulates k F ε) :
    Bound k b (fee ε + toll) := by
  intro T _ J _ h ht signs tag z F hf
  refine le_trans ?_ (add_le_add (average k ht signs tag z F (fun t j ↦ hc _ (hf t j))) le_rfl)
  conv_rhs => rw [← Finset.expect_const (ι := T) Finset.univ_nonempty toll,
    ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun A _ ↦ ?_
  conv_rhs => rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty toll,
    ← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun s _ ↦ smooth k _ _ _ _ _

end

theorem uniform (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i, Bound i (P.eval i) (δ i) := by
  obtain ⟨ε,he,hc⟩ := LabeledProjection.family hl P
  exact ⟨_,negligible_ofReal_add (IntervalFifteen.price_small he) ActiveProducts.loss_small,
    fun i ↦ finite i (hc i)⟩

/-! ## Independent shifts of the genuine stored key -/

section
variable (k : ℕ)
local notation "m" => amount k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "µ" => noise k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (noise k)
local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Ks" => Bits (dimension k)
local notation "sets" => PositiveSet.sets k
local notation "addAt" A:arg => -ActiveProducts.correction k A
local notation "scoreAt" D:arg z:arg => SecretFilter.translated k D (0,z)

theorem positive (A : Rows) : IntervalOrder.change k A (fun _ ↦ true) = addAt A := by
  funext c
  refine NativePad.columns k (P := fun u ↦
    IntervalOrder.change k A (fun _ ↦ true) u = (addAt A) u) ?_ ?_ c
  · intro i
    simp [IntervalOrder.change,SparseClique.fixed_public,ActiveProducts.correction,
      IntervalBits.high,NativeHints.address_public]
  intro i r l
  cases r using Fin.cases with
  | zero =>
    erw [IntervalOrder.change,Pi.neg_apply,SparseClique.fixed_first,Pi.neg_apply,
      ActiveProducts.correction,IntervalBits.high,NativeHints.address_body]
    simp
  | succ j =>
    erw [IntervalOrder.change,ResponseOrder.level k i j.succ l,PositiveSet.positive]
    erw [Pi.neg_apply,SparseClique.pair]
    simp only [show (i ≠ j ∧ i ∈ A ∧ j ∈ A) ↔ (i ∈ A ∧ j ∈ A ∧ i ≠ j) by tauto]
    by_cases hh : i ∈ A ∧ j ∈ A ∧ i ≠ j <;> simp [hh,SparseClique.sign]

theorem public_gap {T : Finset Rows} [Nonempty T] {J : Type} [Fintype J]
    {b h : ℕ} {δ : ℝ} (hu : Bound k b δ) (ht : Room k T h (Fintype.card J))
    (signs : Rows → Ks) (tag : Rows → J) (z : J → Y) (D : J → offer)
    (hf : ∀ j, Mixture wire (D j) b) :
    (𝔼 A ∈ T, |scoreAt (D (tag A)) (IntervalOrder.change k A (signs A) + z (tag A)) -
      score fair (D (tag A))|) ≤ δ := by
  rw [ActiveSet.subtype_mean]
  refine le_trans ?_ (hu ht (fun _ ↦ signs) (fun _ ↦ tag) (fun _ ↦ z) (fun _ ↦ D)
    (fun _ ↦ hf))
  refine Finset.expect_le_expect fun A _ ↦ ?_
  rw [SecretFilter.translated_eq]
  conv_lhs => rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty (score fair (D (tag A.val))),
    ← Finset.expect_sub_distrib]
  simpa only [high,offset,vecMul_zero,sub_zero,add_assoc] using
    (Finset.abs_expect_le Finset.univ (fun s ↦
      observe k µ (D (tag A.val)) s (sig s + IntervalOrder.change k A.val (signs A.val) +
        z (tag A.val)) - score fair (D (tag A.val))))

noncomputable def randomized (D : offer) :=
  𝔼 A ∈ sets, scoreAt D (addAt A)

noncomputable def difference (D : offer) := |score realView D - randomized k D|

theorem compare {b : ℕ} {δ : ℝ} (hk : FreeSet.Ready k) (hs : 4*m ≤ span k)
    (hu : Bound k b δ) (D : offer) (hf : Mixture wire D b) :
    |(adv) D - difference k D| ≤ IntervalTriangle.baseline k D + δ := by
  have ht := PositiveSet.plenty k hk
  let _ : Nonempty sets := IntervalOrder.nonempty k ht
  have hn := Finset.card_pos.mp (show 0 < (PositiveSet.sets k).card from
    by simpa only [Fintype.card_coe] using (Fintype.card_pos (α := ↥sets)))
  have hh := public_gap k hu (budget k hk hs (l := Fintype.card Unit)
    (by rw [Fintype.card_unit]; exact Nat.one_le_pow _ _ (by omega)))
    (fun _ _ ↦ true) (fun _ ↦ ()) (fun _ ↦ 0) (fun _ ↦ D) (fun _ ↦ hf)
  simp only [positive,add_zero] at hh
  have hv : |randomized k D - score fair D| ≤ δ := by
    rw [randomized]
    conv_lhs => rw [← Finset.expect_const hn (score fair D),← Finset.expect_sub_distrib]
    exact (Finset.abs_expect_le _ _).trans hh
  unfold difference advantage score
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact (abs_sub_le _ (score fair D) _).trans
    (add_le_add (le_refl (IntervalTriangle.baseline k D)) ((abs_sub_comm _ _).le.trans hv))

end

theorem comparison (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (F : Observers) (hf : Small F P) :
    DigitSlice.Secure noise F ↔
      negligible (fun i ↦ ENNReal.ofReal (difference i (F i))) := by
  obtain ⟨δ,hd,hc⟩ := uniform hl P
  refine ActiveSet.negligible_iff
    (negligible_ofReal_add (IntervalTriangle.zero_private hl P F hf) hd) ?_
  filter_upwards [FreeSet.ready,FreeSet.sparsity 4] with i hi hs
  exact compare i hi hs (hc i) _ (hf i)

theorem full_iff (hl : OuterLWE.Secure FreeSet.index aux) : Full ↔
    ∀ (P : Polynomial ℕ) (F : Observers), Small F P →
      negligible (fun i ↦ ENNReal.ofReal (difference i (F i))) :=
  ⟨fun h P F hf ↦ (comparison hl P F hf).mp (h P F hf),
    fun h P F hf ↦ (comparison hl P F hf).mpr (h P F hf)⟩

end FormalProof4FHE.LWE.GSWOneCircular.SparseSigns
