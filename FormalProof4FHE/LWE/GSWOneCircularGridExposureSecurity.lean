import FormalProof4FHE.LWE.GSWOneCircularGridExposureMeasurement

/-! # Passive security with the fourth gadget level modulo shared bits -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.GridExposure

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open FreshLabels (Kernel)
open AffineRelations (group terms IsRelation)
open ClassRank (Directions includeShift Supports Fits Energy gap Secure)
open FreshEntropy (reserve Source)
open NativeHints (address relevant body upperPart penalty erase_lower)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open RelationNoise (coefficient)
open Finsupp (linearCombination)
open UpperClass (fiber phase)
open ParityGrid (Layout through)
open GridMoments (table supportAt layer)
open NativeHints (expose)
open NativeCarry (shift)

/-! ## Observations that preserve the additional digit -/

section

open RelativeMask (localTest)
theorem bounded {A B : Type} [Fintype B] (f : A → B → ℝ) (g : A → ℝ)
    (he : ∀ x y, f x y = g x) : (Matrix.of f).rank ≤ 1 := by
  have eq : Matrix.of f = Matrix.vecMulVec g (fun _ : B ↦ (1:ℝ)) := by
    ext i j
    simp [Matrix.vecMulVec,he]
  rw [eq]
  exact Matrix.rank_vecMulVec_le _ _

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Pub" => publicSamples k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "allBits" => (Finset.univ : Finset (Fin (dimension k)))
variable {t a : ℕ} (ι : Layout (dimension k) t (a+2)) (l : Bits (dimension k))
local notation "hClass" => group k (fiber k ι l) (phase k)

local notation "save" => storeTranscript (native k) (n := N) (p := Pub)

def Agrees (u v : Y) : Prop :=
  expose k allBits u = expose k allBits v ∧ through k a u = through k a v ∧
    longer k ι u = longer k ι v ∧
      ∀ i j, (supportAt ι i j).card ≤ a+2 → ∀ b, entry k u i j b = entry k v i j b

def Reads (D : offer) :=
  ∀ (A : Mask) (u v : Y), Agrees k ι u v → D (save (A,u)) = D (save (A,v))

theorem agrees {v : Y} (hv : v ∈ hClass) (u : Y) : Agrees k ι (u+v) u := by
  obtain ⟨hh,he⟩ := unchanged k ι l hv u
  refine ⟨hh,he,longer_add k ι l hv u,fun i j hs b ↦ ?_⟩
  change entry k u i j b + v (levelRow k (i,j.succ) b) = _
  rw [small k ι l hv i j b hs,add_zero]

def Invariant (D : offer) := ∀ (m : Ks) (v : Y), v ∈ group k (fiber k ι m) (phase k) →
  ∀ (A : Mask) (u : Y), D (save (A,u+v)) = D (save (A,u))

theorem stable {D : offer} (hd : Reads k ι D) : Invariant k ι D :=
  fun m _ hv A u ↦ hd A _ _ (agrees k ι m hv u)

theorem rank_one {D : offer} (hd : Invariant k ι D) (X : HelperEntropy.Observation k) :
    (Matrix.of (localTest k (includeShift k (phase k) (fiber k ι l)) D X)).rank ≤ 1 := by
  let H := includeShift k (phase k) (fiber k ι l)
  refine bounded _ (fun A ↦ PairBalance.test k D (X.1 + RelativeMask.masks k H A,X.2)) ?_
  intro A w
  change PairBalance.test k D (X.1 + RelativeMask.masks k H A,X.2 + w.val) =
    PairBalance.test k D (X.1 + RelativeMask.masks k H A,X.2)
  rw [PairBalance.test,PairBalance.test,hd l w.val w.property]

theorem supported {d : ℕ} (h : GridRank.overhead k d ≤ t)
    {D : offer} (hd : Invariant k ι D) : UpperClass.Supported k d D 0 := by
  apply UpperClass.rank k ι h
  exact fun m X ↦ (rank_one k ι m hd X).trans (Nat.one_le_pow _ _ (by decide))

end

end

/-! ## The fourth level with at most one bit per five-element subset omitted -/

section

open PrecisionGates (twoWidths twoWidths_fits)
open Operational (Reusable Through)
open ParityGrid (free)

section

variable (k : ℕ)
local notation "N" => dimension k

def seeds := min (GridRank.overhead k (twoWidths (atRoot k))) (free k 4)

theorem fit : (seeds k+1)^4 ≤ N :=
  (Nat.pow_le_pow_left (Nat.succ_le_succ (min_le_right _ _)) _).trans
    (ParityGrid.filled k (r := 4) (by decide))

abbrev Slots := Layout N (seeds k) 4

theorem layouts : Nonempty (Slots k) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa only [Fintype.card_fun,Fintype.card_option,Fintype.card_fin] using fit k

theorem size_limit : seeds k ≤ 2*(k+1)^2 := by
  by_contra! hn
  apply (Nat.not_lt_of_ge (fit k))
  refine lt_of_le_of_lt ?_ (Nat.pow_lt_pow_left (lt_trans hn (Nat.lt_succ_self _)) (by decide))
  rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq,mul_pow,← pow_mul]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide))

theorem count_bound : (k+1)^3 * (seeds k).choose 5 ≤ N^2 := by
  refine (Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)).trans ?_
  rw [pow_succ' (seeds k) 4,← mul_assoc,sq (dimension k)]
  refine Nat.mul_le_mul ?_ ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans (fit k))
  refine (Nat.mul_le_mul_left _ (size_limit k)).trans ?_
  rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq,mul_left_comm,← pow_add]

theorem price : ∀ᶠ i in atTop, GridRank.overhead i (twoWidths (atRoot i)) ≤ seeds i := by
  filter_upwards [GridRank.rate_three 1] with i hi
  rw [one_mul] at hi
  exact le_min le_rfl hi

end

theorem secure (hl : Hard twoWidths) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hD : Small D P)
    (h : ∀ᶠ i in atTop, ∃ ι : Slots i, Invariant i ι (D i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i))) := by
  apply UpperClass.exact_family twoWidths twoWidths_fits hl P D hD
  filter_upwards [price,h] with i hp hi
  obtain ⟨ι,hd⟩ := hi
  exact supported i ι hp hd

theorem combined (hl : Hard twoWidths) :
    Reusable fresh ∧ Through fresh 14 ∧
    ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      (∀ᶠ i in atTop, ∃ ι : Slots i, Reads i ι (D i)) →
        negligible (fun i ↦ ENNReal.ofReal
          (advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i))) := by
  obtain ⟨hr,ht⟩ := PrecisionGates.twoWidths_family hl
  refine ⟨hr,ht,fun P D hD h ↦ secure hl P D hD ?_⟩
  filter_upwards [h] with i hi
  obtain ⟨ι,hι⟩ := hi
  exact ⟨ι,stable i ι hι⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.GridExposure
