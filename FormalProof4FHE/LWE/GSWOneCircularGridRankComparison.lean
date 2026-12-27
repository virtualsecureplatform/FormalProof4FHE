import FormalProof4FHE.LWE.GSWOneCircularSourceRankComparison
import FormalProof4FHE.LWE.GSWOneCircularParityGridSecurity

/-! # Applying the source comparison to the symmetric carries -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.GridRank
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open Extrapolate (score)
open PairBalance (test)
open RelativeMask (move localTest preserve Approx)

open NativeHints (expose observeBody translated translate_body)
open NativeCarry (shift cancel)
open ParityGrid (Layout encode code free place Place)
open PrecisionGates (twoWidths twoWidths_fits)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)

/-! ## Simultaneous symmetric translations that preserve the exposed digits -/

section

theorem injective {n d a : ℕ} (ι : Layout n d (a+2)) (l : Bits n) :
    Function.Injective (encode ι l) := by
  intro x y h
  funext i
  obtain ⟨p,hp⟩ := ParityGrid.padded (r := a+2) [some i] (by simp)
  have he := congrFun h (ι p)
  change (code ι x (ι p) ^^ l (ι p)) = (code ι y (ι p) ^^ l (ι p)) at he
  rw [ParityGrid.at_slot,ParityGrid.at_slot,hp,hp] at he
  simpa [ParityGrid.parity,ParityGrid.get] using he

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)

local notation "Y" => Affine.Body k
local notation "RingK" => ZMod (modulus k)
local notation "T" => (@Finset.univ (Fin (dimension k)) _)
local notation "Words" => Fin (dimension k) → Fin (dimension k) → ZMod (modulus k)

def table (a : ℕ) (E : Words) : Words := fun i j ↦ (2:RingK)^a * E (min i j) (max i j)

theorem symmetric (a : ℕ) (E : Words) : NativeCarry.Symmetric k (table k a E) := by
  intro i j
  simp only [table,min_comm i j,max_comm i j]

def action (a : ℕ) : (Words) →+ Y where
  toFun E := shift k T (table k a E)
  map_zero' := by
    funext j
    simp [shift,table]
    split <;> simp
  map_add' E F := by
    funext j
    simp only [shift,table,Pi.add_apply]
    split
    · simp
    split <;> simp [mul_add]

theorem hidden (a : ℕ) (E : Words) (b : Y) :
    expose k T (b + action k a E) = expose k T b ∧
    ParityGrid.through k a (b + action k a E) = ParityGrid.through k a b := by
  change expose k T (b + shift k T (table k a E)) = _ ∧
    ParityGrid.through k a (b + shift k T (table k a E)) = _
  constructor
  · rw [NativeHints.expose_add,cancel k T _ (symmetric k a E),add_zero]
  funext i j ℓ
  unfold ParityGrid.through
  erw [Pi.add_apply,NativeCarry.pair]
  split
  · exact ParityGrid.low k ℓ _ _
  rw [add_zero]

variable {d a : ℕ} (ι : Layout (dimension k) d (a+2))
noncomputable def choice (l s : Ks) := (ParityGrid.symmetric (R := RingK) ι l).choose s

theorem actual (l s : Ks) :
    action k a (choice k ι l s) = shift k T (ParityGrid.turn k ι l s) := by
  apply congrArg (shift k T)
  funext i j
  unfold table ParityGrid.turn choice
  rcases le_total i j with h|h
  · rw [min_eq_left h,max_eq_right h]
  rw [min_eq_right h,max_eq_left h,(ParityGrid.symmetric (R := RingK) ι l).choose_spec.1 s j i]

end

end

/-! ## Using an arbitrary short-source comparison on the grid -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "testLaw" => NativeHints.translated k

local notation "Mask" => PlantedMasks.Mask k
local notation "Y" => Affine.Body k

theorem point (D : offer) {d a : ℕ} (ι : Layout (dimension k) d (a+2))
    (A : Mask) (v : Y) (l s : Ks)
    (ha : ParityGrid.model k ι l s = binaryEmbed s ᵥ* A + v) :
    ParityGrid.residual k ι D l s =
      score (testLaw s ((-A,v) + (0,action k a (choice k ι l s)))) D -
      score (testLaw s ((-A,v) + (0,action k a 0))) D := by
  rw [ParityGrid.residual,ha,add_assoc,translate_body,translate_body,actual,map_zero]
  simp only [Prod.mk_add_mk,add_zero]

theorem bound (D : offer) {a : ℕ} (ι : Place k a) (hk : 2 ≤ k) {δ : ℝ}
    (h : ∀ (l : Ks) (z : Obs), SourceRank.gap k (action k a) D
      (encode ι l) z (choice k ι l) 0 ≤ δ) : ParityGrid.gap k ι D ≤ δ := by
  obtain ⟨A,v,ha⟩ := ParityGrid.model_affine k ι hk
  unfold ParityGrid.gap
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun l _ ↦ ?_)
  refine (Finset.abs_expect_le _ _).trans (le_trans ?_ (h l (-A l,v l)))
  refine Finset.expect_le_expect fun x _ ↦ ?_
  rw [point k D ι (A l) (v l) l _ (ha l _ ⟨x,rfl⟩)]
  exact le_rfl

end

section

local notation "Adv" => fun (i : ℕ) (D : ViewObserver i) ↦
  advantage (native i) (dimension i) (publicSamples i) (fresh i) D

theorem family {a : ℕ} (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i) (hl : Hard dims)
    (hp : ParityGrid.Suitable a dims) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hD : Small D P) (r : ℕ → ℕ)
    (η : ℕ → ℝ) (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (hr : ∀ᶠ i in atTop, 2*i ≤ free i (a+2) ∧
      (dimension i+1)^dims (atRoot i) * (4*(r i+1)) ≤ 2^(free i (a+2)-2*i))
    (ht : ∀ᶠ i in atTop, Approx i (action i a) (D i) (r i) (η i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  rw [ParityGrid.iff_gap dims hd hl hp P D hD (fun i ↦ place i a)]
  obtain ⟨ε,hε,he⟩ := SourceRank.uniform dims hd hl P
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hε (negligible_ofReal_add hη hη))
  filter_upwards [he,ht,hr,eventually_ge_atTop 2] with i hi ha hn hk
  apply ENNReal.ofReal_le_ofReal
  refine bound i (D i) (place i a) hk fun l z ↦ ?_
  exact hi _ (action i a) _ _ _ _ (hD i) ha hn.1 hn.2 _ (injective _ l) z _ _

end

end FormalProof4FHE.LWE.GSWOneCircular.GridRank
