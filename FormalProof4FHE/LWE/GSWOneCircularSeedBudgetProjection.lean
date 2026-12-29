import FormalProof4FHE.LWE.GSWOneCircularSecretFilterSecurity
import FormalProof4FHE.LWE.GSWOneCircularLocalLevelsSecurity

/-! # An explicit seed budget for labeled translations on a local block -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SeedBudget
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalDepth (observe)
open OuterLWE (value Close)
open IntervalCover (noise)
open FreeSet (aux)
open DigitSlice (Observers)
open IntervalFifteen (price)
open PrecisionBudget (span)
open LocalInterval (Partition block expand AffineOn Priced)
open ParityGrid (Layout Place encode belongs free)

/-! ## The seed length needed for an arbitrary translated experiment -/

section

theorem injective {n d r : ℕ} (ι : Layout n d (r+1)) (l : Bits n) :
    Function.Injective (encode ι l) := by
  intro x y h
  funext i
  obtain ⟨p,hp⟩ := ParityGrid.padded (r := r+1) [some i] (by simp)
  have he := congrFun h (ι p)
  simp only [encode,Parity.combine,ParityGrid.at_slot,hp] at he
  cases hz : l (ι p) <;> simpa [ParityGrid.parity,ParityGrid.get,hz] using he

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "g" => native k
local notation "Rows" => Finset (Fin (dimension k))

local notation "w" => width (FreeSet.index k)

local notation "D₀" => aux k

def Enough (n d b : ℕ) := 2^b * (n+1)^D₀ * 2^(2*w) ≤ 2^d

open NativeShort (overlap)

def common (H : Rows) (s c : Ks) := ∑ i ∈ H, (s i).toNat * (c i).toNat

theorem bounded (H : Rows) (s c : Ks) : common k H s c ≤ H.card := by
  unfold common
  refine (Finset.sum_le_sum («g» := fun _ ↦ (1:ℕ)) ?_).trans (by simp)
  intro i _
  cases s i <;> cases c i <;> decide

theorem split (H : Rows) (s t c : Ks) (h : ∀ i ∉ H, s i = t i) :
    overlap s c = common k H s c + common k Hᶜ t c := by
  unfold overlap common
  rw [← Finset.sum_add_sum_compl H]
  refine congrArg (_ + ·) (Finset.sum_congr rfl ?_)
  exact fun i hi ↦ by rw [h i (Finset.mem_compl.mp hi)]

theorem energy {d b : ℕ} {L : Type} [Fintype L] (key : Bits d → Ks)
    (hk : Function.Injective key) (tag : Bits d → L)
    (ht : Fintype.card L ≤ 2^b) (H : Rows) (t : Ks) (hu : ∀ x i, i ∉ H → key x i = t i)
    (hs : Enough k H.card d b) :
    ProjectionTest.Energy k key tag D₀ ((1/2:ℝ)^w) := by
  intro C f hf
  let a (x : Bits d) (j : Fin D₀) : Fin (H.card+1) :=
    ⟨common k H (key x) (C j),Nat.lt_succ_of_le (bounded k H (key x) (C j))⟩
  let v (z : Fin D₀ → Fin (H.card+1)) (j : Fin D₀) : Fin (N+1) :=
    ⟨min N ((z j).val + common k Hᶜ t (C j)),by omega⟩
  have hv (x) : BinaryAux.code C (key x) = v (a x) := by
    funext j
    apply Fin.ext
    simp only [BinaryAux.code,v,a,← split k H _ _ _ (hu x),min_eq_right
      (BinaryAux.overlap_le (key x) (C j))]
  simp only [hv]
  refine LocalReserve.selection w (fun x ↦ (tag x,a x)) (fun i x ↦ f i.1 (v i.2) (key x))
    (fun _ ↦ LocalReserve.unit _ (hf _ _) _ hk) ?_
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)).trans hs

end

end

/-! ## Translation choices on a binary seed -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "view" => StoredParity.Circuit.View k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "Y" => Affine.Body k
local notation "Obs" => HelperEntropy.Observation k
local notation "µ" => noise k
local notation "idealView" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)

local notation "S" => StoredParity.Circuit.wires k

variable {d : ℕ} {L : Type} (key : Bits d → Bits (dimension k))
  (tag : Bits d → L)
  (he : ProjectionTest.Energy k key tag (aux k) ((1/2:ℝ)^width (FreeSet.index k)))
variable {P : Polynomial ℕ} {ε : ℝ}
  (hc : ∀ f : StoredParity.Circuit.View k → Bool,
    Builds (StoredParity.Circuit.wires k) {f} (P.eval k) →
      Close k (noise k) (fun X ↦ pure (f X)) (aux k) ε)

include he hc in
theorem translated (F : offer) (hf : Mixture S F (P.eval k)) (z : L → Obs) :
    (𝔼 x, |value k µ F (key x) (z (tag x)) - score idealView F|) ≤ price k ε := by
  let _ : Fintype (view) := Fintype.ofEquiv _ (encoding g N pub).symm
  let v := fun (x : Bits d) ↦ IntervalFifteen.fixed k (fun _ ↦ z (tag x)) (key x)
  obtain ⟨f,hf,hh⟩ := NativeHints.for_labels (fun _ : Bits d ↦ ()) (fun _ ↦ F) (fun _ ↦ hf)
    (fun _ ↦ v) (fun _ _ ↦ idealView)
  simp only [v,IntervalFifteen.fixed_score,IntervalDepth.law] at hh
  exact hh.trans (ProjectedBatch.translated_bound k µ _ _ he
    _ (hc _ (hf ())) z)

include he hc in
theorem affine (F : offer) (hf : Mixture S F (P.eval k)) (G : Bits d → Y)
    (hG : ∃ (A : L → PlantedMasks.Mask k) (v : L → Y),
      ∀ x, G x = binaryEmbed (key x) ᵥ* A (tag x) + v (tag x)) :
    (𝔼 x, |observe k µ F (key x) (G x) - score idealView F|) ≤ price k ε := by
  obtain ⟨A,v,hv⟩ := hG
  refine le_trans (le_of_eq ?_) (translated k key tag he hc F hf (fun l ↦ (-A l,v l)))
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  rw [hv,value,NativeParity.offset_run]
  simp only [NativeParity.offset,vecMul_neg,sub_neg_eq_add,add_comm (v _)]
  rfl

include he hc in
theorem compare (F : offer) (hf : Mixture S F (P.eval k)) (G : Bits d → Y)
    (hG : ∃ (A : L → PlantedMasks.Mask k) (v : L → Y),
      ∀ x, G x = binaryEmbed (key x) ᵥ* A (tag x) + v (tag x)) :
    (𝔼 x, |observe k µ F (key x) (G x) - observe k µ F (key x) 0|) ≤
      price k ε + price k ε := by
  have h₀ := affine k key tag he hc F hf (fun _ ↦ 0)
    ⟨0,0,fun _ ↦ by simp⟩
  refine le_trans ?_ (add_le_add (affine k key tag he hc F hf G hG) h₀)
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun _ _ ↦ (abs_sub_le _ _ _).trans
    (add_le_add le_rfl (abs_sub_comm _ _).le)

end

/-! ## Pricing parity encodings on an arbitrary local block -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "view" => StoredParity.Circuit.View k
local notation "pureD" f:arg => fun X ↦ (pure (f X) : ProbComp Bool)
local notation "µ" => noise k

local notation "w" => width (FreeSet.index k)

local notation "S" => StoredParity.Circuit.wires k
local notation "D₀" => aux k

def Fits (j a b : ℕ) := Enough k (dimension j) (free j (a+2)) b

theorem local_energy {j a b : ℕ} (e : Partition k j) (ι : Place j a)
    (l : Ks) {L : Type} [Fintype L] (tag : Bits (free j (a+2)) → L)
    (ht : Fintype.card L ≤ 2^b) (hs : Fits k j a b) :
    ProjectionTest.Energy k (encode (expand k e ι) l) tag D₀ ((1/2:ℝ)^w) := by
  refine energy k _ (injective _ l) tag ht (block k e) l ?_ ?_
  · intro x i hi
    simp [encode,Parity.combine,LocalInterval.untouched k e ι x i hi]
  rwa [LocalInterval.block_card]

theorem priced {j a : ℕ} (hs : Fits k j a 0) {P : Polynomial ℕ} {ε : ℝ}
    (hc : ∀ f : view → Bool, Builds S {f} (P.eval k) → Close k µ (pureD f) D₀ ε) :
    Priced k j a P (price k ε + price k ε) := by
  intro e ι G hG F hf
  refine Finset.expect_le Finset.univ_nonempty fun l _ ↦ ?_
  have he := local_energy k e ι l (fun _ ↦ ()) (by simp) hs
  obtain ⟨A,v,hv⟩ := hG l
  exact compare k _ _ he hc F hf (fun x ↦ G l (encode (expand k e ι) l x))
    ⟨fun _ ↦ A,fun _ ↦ v,fun x ↦ hv _ ⟨x,rfl⟩⟩

end

theorem paid (hl : OuterLWE.Secure FreeSet.index aux) {j a : ℕ → ℕ}
    (hs : ∀ᶠ i in atTop, Fits i (j i) (a i) 0) :
    LocalLevels.Paid j a := by
  intro P
  obtain ⟨ε,he,hc⟩ := OuterLWE.family hl P
  have hp := IntervalFifteen.price_small he
  refine ⟨_,negligible_ofReal_add hp hp,?_⟩
  filter_upwards [hs] with i hi
  exact priced i hi (hc i)

end FormalProof4FHE.LWE.GSWOneCircular.SeedBudget
