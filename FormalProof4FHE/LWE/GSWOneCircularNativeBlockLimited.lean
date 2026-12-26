import FormalProof4FHE.LWE.GSWOneCircularNativeBlockDigits

/-! # Processing a short summary of adaptively hidden middle bits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeBlock
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativeNoisy (test sample base length hint rate)
open NativeShift (shifted shifted_gates shift_ideal)
open NativeBias (uniform_average)
open NativePad (encode freshAt fresh_eq)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open Restriction (join masks Masks joined)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage
open NativeNoisy (Fits Efficient slice shift average separated fixed)

/-! ## Processing a short summary of adaptively hidden middle bits -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Half" => (1/2:ℝ)^k
local notation "Kp" => Bits (length k)
local notation "V" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)

local notation "Check" => HelperEntropy.Observation k → ProbComp Bool
local notation "RawTest" => NativeNoisy.Test k
local notation "Cells" => Finset (Fin (dimension k))
local notation "chooseSet" => (Fin (dimension k) → ZMod (base k)) → Finset (Fin (dimension k))
open LeftoverHash (binarySubsetSum)
open NativeDouble (free)

local notation "Plan" => (Cmat) → chooseSet

/-- On each cell keep at most m different response functions on the marked
batch. Both the selected positions and the permitted functions may depend
on the matrix and the visible part of the hint. -/
structure Limited (d m : ℕ) (I : Cells) (F : RawTest) (U : Plan) : Prop where
  subset : ∀ C h, U C h ⊆ I
  enough : ∀ C h, Enough k d (U C h).card
  stay : ∀ C h h', visible k (U C h) h h' → U C h' = U C h
  few : ∀ C h, ∃ L : Finset (Line k), L.card ≤ m ∧
    ∀ h', visible k (U C h) h h' → row k (slice k F C h') ∈ L

def Reads (d m : ℕ) (I : Cells) (F : RawTest) := ∃ U, Limited k d m I F U

variable {d m : ℕ} {I : Finset (Fin (dimension k))} {F : NativeNoisy.Test k}
  {U : (Fin (length k) → Fin (dimension k) → ZMod (base k)) →
    (Fin (dimension k) → ZMod (base k)) → Finset (Fin (dimension k))}

theorem stable (h : Limited k d m I F U) (C : Cmat) (y : V) :
    Consistent (available k I (U C) y) := by
  intro s v hv
  have he := h.stay C _ _ (free_visible k I _ y s v hv)
  simp only [available,he]

def ask (I : Cells) (F : RawTest) (t : Kp) (C : Cmat) (y : V) (s : Ks) : Check :=
  shift k F t C (addBits k I y s)

theorem enough_rows (h : Limited k d m I F U) (t : Kp) (C : Cmat) (y : V) (s : Ks) :
    Few k (ask k I F t C y) (available k I (U C) y s) s m := by
  obtain ⟨L,hL,hf⟩ := h.few C (addBits k I y s)
  let z := NativePad.markBatch k (NativeNoisy.masked k t)
  let move := fun (f : Line k) (X : Obs) ↦ f (X + z)
  refine ⟨L.image move,Finset.card_image_le.trans hL,fun v hv ↦ ?_⟩
  exact Finset.mem_image.mpr ⟨_,hf _ (free_visible k I _ y s v hv),rfl⟩

theorem cell_bound (h : Limited k d m I F U) (P : Polynomial ℕ) (hf : Fits k F (P.eval k))
    {δ : ℝ} (hp : Price k (narrow k) d ((queryPoly P).eval k) m δ) (hδ : 0 ≤ δ)
    (t : Kp) (C : Cmat) (y : V) :
    (𝔼 s, loss k (narrow k) (ask k I F t C y s) s) ≤ δ + failure k d I (U C) y := by
  refine priced k (narrow k) hp hδ _ (fun s ↦ ?_) _ (stable k h C y) (enough_rows k h t C y)
  exact NativePad.add_gates k P _ (hf C (addBits k I y s))
    (NativePad.markBatch k (NativeNoisy.masked k t))

theorem compared (hk : 6 ≤ k) (h : Limited k d m I F U) (P : Polynomial ℕ)
    (hf : Fits k F (P.eval k)) {δ : ℝ} (hp : Price k (narrow k) d ((queryPoly P).eval k) m δ)
    (hδ : 0 ≤ δ) (η : V) :
    |score (NativeNoisy.fixed k η (mask k I)) F - separated k F (mask k I) η| ≤
      δ + (Half + Half) := by
  rw [NativeNoisy.shift_real,NativeNoisy.separated,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  have ht := failure_hash k hk d I U h.subset h.enough η
  refine le_trans ?_ (add_le_add le_rfl ht)
  conv_rhs => rw [← Finset.expect_const (ι := Kp) Finset.univ_nonempty δ,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun t _ ↦ ?_
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  conv_rhs => rw [← Finset.expect_const (ι := (Cmat)) Finset.univ_nonempty δ,
    ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun C _ ↦ ?_
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  have hh := cell_bound k h P hf hp hδ t C (binarySubsetSum C t + η)
  simp only [loss,ask,NativeNoisy.shift_uniform] at hh
  simp only [as_hint,NativeNoisy.average]
  exact hh

theorem fixed_bound (hk : 6 ≤ k) (h : Reads k d m I F) (P : Polynomial ℕ)
    (hf : Fits k F (P.eval k)) {δ : ℝ} (hp : Price k (narrow k) d ((queryPoly P).eval k) m δ)
    (hδ : 0 ≤ δ) (η : V) :
    |score (NativeNoisy.fixed k η (mask k I)) F - score ($ᵗ NativeNoisy.Sample k) F| ≤
      δ + (Half + Half) + Half :=
  (abs_sub_le _ _ _).trans (add_le_add (compared k hk h.choose_spec P hf hp hδ η)
    (NativeNoisy.separated_bound k hk F _ η))

end

/-! ## The single noisy LWE challenge with most of every hint disclosed -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Half" => (1/2:ℝ)^k
local notation "Label" => Bits (dimension k) → Bits (dimension k)
local notation "R" => ZMod (base k)
local notation "Kp" => Bits (length k)
local notation "V" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)

local notation "RawTest" => NativeNoisy.Test k
local notation "Pos" => Fin (dimension k)
open LeftoverHash (binarySubsetSum)
open NativeDouble (free)

open NativeHold (moveHint omitAt word advantageAt genuine_score independent_score)
open NativeBias (iid_average)
local notation "uniform" => ($ᵗ NativeNoisy.Sample k)
local notation "costAt" => (fun δ : ℝ ↦ δ + (Half + Half) + Half)

theorem hint_shift (C : Cmat) (t : Kp) (x : Ks) (η z : V) :
    hint k C t x η + z = hint k C t x (η + z) := by
  funext j
  simp only [NativeNoisy.hint,NativeNoisy.offset,Pi.add_apply,add_assoc]

theorem score_shift (x : Label) (F : RawTest) (z : V) :
    score (sample k x) (moveHint k F z) = expectation (NativeNoisy.errors k)
      (fun η ↦ score (NativeNoisy.fixed k (η + z) x) F) := by
  rw [NativeNoisy.score_eq]
  refine congrArg (expectation _) ?_
  funext η
  simp only [score,NativeNoisy.fixed,bind_assoc,LawfulMonad.pure_bind,moveHint,hint_shift]

theorem sample_bound {d m : ℕ} {I : Finset (Fin (dimension k))} {F : NativeNoisy.Test k}
    (hk : 6 ≤ k) (h : Reads k d m I F) (P : Polynomial ℕ) (hf : Fits k F (P.eval k))
    {δ : ℝ} (hp : Price k (narrow k) d ((queryPoly P).eval k) m δ) (hδ : 0 ≤ δ) (z : V) :
    |score (sample k (mask k I)) (moveHint k F z) - score uniform F| ≤ costAt δ := by
  rw [score_shift,← expectation_const (NativeNoisy.errors k) (score uniform F)]
  exact iid_average _ _ _ (fun η _ ↦ fixed_bound k hk h P hf hp hδ _)

theorem whole (s : Ks) : mask k Finset.univ s = s := by
  funext j
  simp [mask,Interaction.replace]

theorem exceptAt (i : Pos) : mask k (Finset.univ.erase i) = omitAt k i := by
  funext s j
  by_cases hj : j = i <;> simp [hj,mask,Interaction.replace,omitAt,blank]

theorem whole_bound {d m : ℕ} {F : NativeNoisy.Test k}
    (hk : 6 ≤ k) (h : Reads k d m Finset.univ F) (P : Polynomial ℕ)
    (hf : Fits k F (P.eval k)) {δ : ℝ} (hp : Price k (narrow k) d ((queryPoly P).eval k) m δ)
    (hδ : 0 ≤ δ) :
    |score (sample k id) F - score uniform F| ≤ costAt δ := by
  have h₀ : moveHint k F 0 = F := by funext p; simp [moveHint]
  have hc : mask k Finset.univ = id := funext (whole k)
  simpa only [hc,h₀] using sample_bound k hk h P hf hp hδ 0

theorem challenge_bound {d m : ℕ} {F : NativeNoisy.Test k} (i : Pos)
    (hk : 6 ≤ k) (h : Reads k d m (Finset.univ.erase i) F) (P : Polynomial ℕ)
    (hf : Fits k F (P.eval k)) {δ : ℝ} (hp : Price k (narrow k) d ((queryPoly P).eval k) m δ)
    (hδ : 0 ≤ δ) : advantageAt k i F ≤ costAt δ + costAt δ := by
  have h₀ : moveHint k F 0 = F := by funext p; simp [moveHint]
  have he (z : V) := sample_bound k hk h P hf hp hδ z
  simp only [exceptAt] at he
  rw [advantageAt,genuine_score,independent_score,NativeHold.random_mean]
  refine (abs_sub_le _ (score uniform F) _).trans (add_le_add ?_ ?_)
  · simpa only [h₀,NativeHold.ordinary] using he 0
  rw [abs_sub_comm]
  conv_lhs => rw [← Finset.expect_const (ι := R) Finset.univ_nonempty (score uniform F)]
  exact uniform_average _ _ fun u ↦ he (word k i u)

theorem prices (d : ℕ → ℕ) (hl : Hard d) (P J : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal
      (δ k + ((1/2:ℝ)^k + (1/2:ℝ)^k) + (1/2:ℝ)^k)) ∧
      ∀ i, 0 ≤ δ i ∧ Price i (narrow i) (d i) ((queryPoly P).eval i) (J.eval i) (δ i) := by
  obtain ⟨ε,he,h⟩ := pricing d hl (queryPoly P) J
  have he' : negligible (fun i ↦ ENNReal.ofReal (max (ε i) 0)) := by
    simpa using he
  have ht := DiscreteGaussianTail.half_pow_negligible
  refine ⟨fun i ↦ max (ε i) 0,negligible_ofReal_add
    (negligible_ofReal_add he' (negligible_ofReal_add ht ht)) ht,fun i ↦ ⟨le_max_right _ _,?_⟩⟩
  intro e b L hL hj z F hf
  exact (h i e b L hj z F hf).trans (le_max_left _ _)

theorem whole_secure (d : ℕ → ℕ) (hl : Hard d) (P J : Polynomial ℕ)
    (F : ∀ i, NativeNoisy.Test i) (hf : Efficient F P)
    (h : ∀ᶠ k in atTop, Reads k (d k) (J.eval k) Finset.univ (F k)) :
    negligible (fun k ↦ ENNReal.ofReal |score (sample k id) (F k) -
      score ($ᵗ NativeNoisy.Sample k) (F k)|) := by
  obtain ⟨δ,he,hp⟩ := prices d hl P J
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [eventually_ge_atTop 6,h] with i hi h
  exact ENNReal.ofReal_le_ofReal (whole_bound i hi h P (hf i) (hp i).2 (hp i).1)

/-- The marked batch is unrestricted. Even the selected hint words
retain every bit outside the middle position. -/
theorem challenge_secure (d : ℕ → ℕ) (hl : Hard d) (P J : Polynomial ℕ)
    (F : ∀ i, NativeNoisy.Test i) (hf : Efficient F P) (j : NativeHold.Index)
    (h : ∀ᶠ k in atTop, Reads k (d k) (J.eval k) (Finset.univ.erase (j k)) (F k)) :
    negligible (fun k ↦ ENNReal.ofReal (advantageAt k (j k) (F k))) := by
  obtain ⟨δ,he,hp⟩ := prices d hl P J
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add he he)
  filter_upwards [eventually_ge_atTop 6,h] with i hi h
  exact ENNReal.ofReal_le_ofReal (challenge_bound i (j i) hi h P (hf i) (hp i).2 (hp i).1)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeBlock
