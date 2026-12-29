import FormalProof4FHE.LWE.GSWOneCircularPricedMasksSecurity

/-! # Charging one event under the full uniform stored law -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.UniformFlags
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
open Mini.Remix (atRoot)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshEntropy (reserve)
open VisibleBodies (Fits)
open InsideBudget (rows)

open NativeAux (combine combined)
open IntervalCover.Circuit.Gates.Decode (unpack)
open MaskBounds (Given Sandwich)
open PricedMasks (Rare)

/-! ## Charging a uniform test after completing the selected columns -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Obs" => HelperEntropy.Observation k
local notation "ac" => NativeParity.accept
local notation "offer" => ViewObserver k
local notation "test" => liftObserver (native k) (dimension k) (publicSamples k)
local notation "wire" => StoredParity.Circuit.wires k
local notation "Pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := Pub)
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "sel" => Affine.Digits.Splice.select k
local notation "Plan" => Fin (count k) → Bool
local notation "View" => StoredParity.Circuit.View k
local notation "price" G:arg y:arg => ENNReal.toReal (Pr[= true | G y])
local notation "prior" => score ($ᵗ HelperEntropy.Observation k)
variable {m d b g : ℕ}

def shuffle (α : Plan) (P : Obs × Obs) := (sel α P.2 P.1,sel α P.1 P.2)

theorem inverse (α : Plan) : Function.Involutive (shuffle k α) := by
  intro x
  apply Prod.ext <;> apply Prod.ext
  · ext i j; cases h : α j <;> simp [shuffle,Affine.Digits.Splice.select,h]
  · funext j; cases h : α j <;> simp [shuffle,Affine.Digits.Splice.select,h]
  · ext i j; cases h : α j <;> simp [shuffle,Affine.Digits.Splice.select,h]
  · funext j; cases h : α j <;> simp [shuffle,Affine.Digits.Splice.select,h]

theorem uniform (α : Plan) (F : Obs → ℝ) :
    (𝔼 y, 𝔼 x, F (sel α x y)) = 𝔼 X, F X := by
  have hh := Fintype.expect_equiv (Function.Involutive.toPerm (shuffle k α) (inverse k α))
    (fun P ↦ F (sel α P.2 P.1)) (fun P ↦ F P.1) (fun _ ↦ rfl)
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product] at hh
  simpa only [Finset.expect_const Finset.univ_nonempty] using hh

theorem prior_eq (G : offer) : score fair G = prior (test G) := by
  simp only [score,GSWOneCircular.ideal,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,
    LawfulMonad.pure_bind]
  rfl

noncomputable def complete (α : Plan) (G : offer) : offer :=
  fun y ↦ fair >>= combined k α G y

theorem efficient (α : Plan) {G : offer} (hG : Mixture wire G g) :
    Mixture wire (complete k α G) g := by
  apply JointCompression.mixture fair (D := fun x y ↦ combined k α G y x)
  intro x
  have he : (fun y ↦ combined k α G y x) = combined k (fun j ↦ !(α j)) G x := by
    funext y
    simp only [NativeAux.combined,NativeAux.combine_flip k α y x]
  rw [he]
  exact (NativeAux.combined_small k _ _ hG).1 x

theorem cost (α : Plan) (G : offer) (y : View) :
    price (complete k α G) y = prior (test (combined k α G y)) := by
  rw [← prior_eq]
  rfl

theorem mean (α : Plan) (G : offer) : score fair (complete k α G) = score fair G := by
  rw [prior_eq,UniformCover.average,prior_eq,UniformCover.average,
    ← uniform k α (ac (test G))]
  refine Finset.expect_congr rfl fun y _ ↦ ?_
  change price (complete k α G) (save y) = _
  rw [cost,UniformCover.average]
  simp only [liftObserver,NativeAux.combined,NativeAux.combine,unpack,NativeParity.accept,
    readView_storeTranscript]

end

/-! ## Mean failure probability on the whole independent uniform input -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "test" => liftObserver (native k) (dimension k) (publicSamples k)
local notation "Rows" => Finset (Fin (dimension k))
local notation "inner" => InternalCounts.active k
local notation "prior" => score ($ᵗ HelperEntropy.Observation k)
variable {m d b g : ℕ}

def Enough (T : Rows) (D G : offer) (m d b : ℕ) :=
  ∀ y, Sandwich k T (test (combined k (inner T) D y)) m d b
    (prior (test (combined k (inner T) G y)))

theorem given (T : Rows) {D G : offer} (ht : Enough k T D G m d b) :
    Given k T D m d b 0 (complete k (inner T) G) := by
  intro y
  rw [cost,zero_add]
  exact ht y

end

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

local notation "Sets" i:arg => Finset (Fin (dimension i))

open Operational (Reusable Through)

open VisibleBounds (block)

def Allows (dims : ℕ → ℕ) (D G : ∀ i, ViewObserver i) :=
  ∀ᶠ i in atTop, ∃ (T : Sets i) (m d b : ℕ), Fits i T.card m d b (dims (atRoot i)) ∧
    Enough i T (D i) (G i) m d b

theorem security (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P Q : Polynomial ℕ) (D G : ∀ i, ViewObserver i)
    (hD : Small D P) (hG : Small G Q) (hg : Rare G) (ht : Allows dims D G) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  let Ready (i : ℕ) (T : Sets i) := ∃ m d b, Fits i T.card m d b (dims (atRoot i)) ∧
    Enough i T (D i) (G i) m d b
  have hx (i : ℕ) : ∃ T : Sets i, (∃ A, Ready i A) → Ready i T := by
    by_cases h : ∃ A, Ready i A
    · exact ⟨h.choose,fun _ ↦ h.choose_spec⟩
    exact ⟨∅,fun hh ↦ (h hh).elim⟩
  choose T hT using hx
  let R := fun i ↦ complete i (InternalCounts.active i (T i)) (G i)
  have hr : Rare R := by
    simpa only [Rare,R,mean] using hg
  refine PricedMasks.security dims hd hl P Q D R hD (fun i ↦ efficient i _ (hG i))
    hr (fun _ ↦ 0) ?_ ?_
  · simp only [ENNReal.ofReal_zero]
    exact negligible_zero
  filter_upwards [ht] with i hi
  obtain ⟨m,d,b,hf,hw⟩ := hT i hi
  exact ⟨T i,m,d,b,hf,given i (T i) hw⟩

def Eligible (D G : ∀ i, ViewObserver i) :=
  ∀ᶠ i in atTop, ∃ T : Sets i, VisibleBounds.target i ≤ T.card ∧
    Enough i T (D i) (G i) (count i) (block i) (rows i)

theorem combined_family (hl : Hard twoWidths) :
    Reusable fresh ∧ Through fresh 14 ∧
    ∀ (P Q : Polynomial ℕ) (D G : ∀ i, ViewObserver i), Small D P → Small G Q →
      Rare G → Eligible D G → negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨hr,ht⟩ := PrecisionGates.twoWidths_family hl
  refine ⟨hr,ht,fun P Q D G hD hG hg hh ↦
    security twoWidths twoWidths_fits hl P Q D G hD hG hg ?_⟩
  filter_upwards [VisibleBounds.many,hh] with i hi hs
  obtain ⟨T,hT,hw⟩ := hs
  exact ⟨T,_,_,_,⟨hi.1,(VisibleBounds.limit_eq i).le.trans hT⟩,hw⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.UniformFlags
