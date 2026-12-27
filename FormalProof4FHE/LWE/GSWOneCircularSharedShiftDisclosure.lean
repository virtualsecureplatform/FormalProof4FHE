import FormalProof4FHE.LWE.GSWOneCircularSharedShiftAffine

/-! # Revealing the shifts adaptively -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SharedShift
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
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open NativePublic (run)
open NativeParity (accept)
open Tangent.Clique.Direct
open NativeShift (shifted shifted_gates shift_ideal)
open MaskCoins (stamp phase signal assign assign_at assign_out coins coins_at)
open StoredParity.Circuit (Circular)

/-! ## Adaptive disclosures whose unused positions are stable -/

section

variable {n l u h : ℕ}
local notation "Pool" => Fin l ↪ Fin n

local notation "Aux" => Fin h ↪ Fin l
local notation "Hidden" => Bits h
local notation "Coins" => Bits l

/-- Changing only unqueried bits preserves which positions are unqueried. -/
def Stable (E : Coins → Aux) := ∀ w v, E (assign (E w) w v) = E w

noncomputable def flip (E : Coins → Aux) (v : Hidden) (w : Coins) : Coins :=
  assign (E w) w (Parity.combine (w ∘ E w) v)

theorem flip_twice (E : Coins → Aux) (hE : Stable E) (v : Hidden) :
    Function.Involutive (flip E v) := by
  intro w
  have he : E (flip E v w) = E w := hE w _
  rw [flip,he]
  funext j
  by_cases hj : j ∈ Set.range (E w)
  · obtain ⟨i,rfl⟩ := hj
    rw [assign_at]
    change ((flip E v w (E w i) ^^ v i) = w (E w i))
    simp [flip,assign_at,Parity.combine]
  rw [assign_out _ _ _ _ hj]
  exact assign_out _ _ _ _ hj

theorem refresh (E : Coins → Aux) (he : Stable E) (F : Coins → ℝ) :
    (𝔼 w, F w) = 𝔼 w, 𝔼 v, F (assign (E w) w v) := by
  have hr (w : Coins) : (𝔼 v, F (flip E v w)) = 𝔼 v, F (assign (E w) w v) :=
    Fintype.expect_equiv (Parity.flipBy (w ∘ E w)) _ _ fun _ ↦ rfl
  simp only [← hr]
  rw [Finset.expect_comm]
  symm
  exact NativeWord.same_mean (fun v ↦ Fintype.expect_equiv ((flip_twice E he v).toPerm _)
    _ F (fun _ ↦ rfl))

end

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index levelRow signal_product at_level at_public product)
variable (k : ℕ) {b l u h : ℕ} {δ : ℝ}
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "S" => StoredParity.Circuit.wires k
local notation "Pool" => Fin l ↪ Fin (dimension k)

local notation "Coins" => Bits l

local notation "Shared" => Bits l → ViewObserver k
local notation "Aux" => Fin h ↪ Fin l
local notation "Views" => Bits (dimension k) → Bits l → ViewObserver k
local notation "bill" => δ + (1/2:ℝ)^k

def Reads (h b p : ℕ) (F : Views) :=
  ∃ E : Coins → (Fin h ↪ Fin l), Stable E ∧
    ∀ w, ∃ z : Ks → Coins → Fin b, ∃ D : Fin b → offer,
      (∀ i, Mixture S (D i) p) ∧
        ∀ s v, F s (assign (E w) w v) = D (z s (assign (E w) w v))

theorem adaptive (P : Polynomial ℕ) (hp : RowSwap.Price k u ((queryPoly P).eval k) b δ)
    (hδ : 0 ≤ δ) (L : Pool) (hl : 3*(u+k) ≤ h)
    (F : Views) (hF : Reads k h b (P.eval k) F) :
    (𝔼 r, 𝔼 s, loss k L F s r) ≤ bill := by
  obtain ⟨E,he,hr⟩ := hF
  rw [refresh E he]
  apply Finset.expect_le Finset.univ_nonempty
  intro w _
  obtain ⟨z,D,hd,hz⟩ := hr w
  have ht := restricted k P hp hδ L (E w) w hl z D hd
  simp only [loss,hz]
  exact ht

theorem fixed (e : Aux) (D : Shared) (hd : ∀ r, Mixture S (D r) b)
    (hx : ∀ w v, D (assign e w v) = D w) : Reads k h 1 b (fun _ r ↦ D r) := by
  exact ⟨fun _ ↦ e,fun _ _ ↦ rfl,
    fun w ↦ ⟨fun _ _ ↦ 0,fun _ ↦ D w,fun _ ↦ hd w,fun _ v ↦ hx w v⟩⟩

end

/-! ## The two joint distributions and their independent comparison -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index levelRow signal_product at_level at_public product)
variable (k : ℕ) {b l u h : ℕ} {δ : ℝ}
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "idealView" => GSWOneCircular.ideal (native k) N pub
local notation "Pool" => Fin l ↪ Fin (dimension k)

local notation "Coins" => Bits l

local notation "Shared" => Bits l → ViewObserver k
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (fresh k)
local notation "bill" => δ + (1/2:ℝ)^k

noncomputable def shared (L : Pool) (D : Shared) :=
  𝔼 r, score (view k L r) (D r)

noncomputable def independent (L : Pool) (D : Shared) :=
  𝔼 w, 𝔼 r, score (view k L r) (D w)

noncomputable def baseline (D : Shared) :=
  𝔼 w, score idealView (D w)

noncomputable def gap (L : Pool) (D : Shared) :=
  |shared k L D - independent k L D|

theorem differ (L : Pool) (D : Shared) :
    |shared k L D - baseline k D| ≤ 𝔼 r, 𝔼 s, loss k L (fun _ r ↦ D r) s r := by
  rw [shared,baseline,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect ?_)
  intro r _
  rw [score_view,← Finset.expect_const (Finset.univ_nonempty (α := Ks))
    (score idealView (D r)),← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

theorem observed (P : Polynomial ℕ) (hp : RowSwap.Price k u ((queryPoly P).eval k) b δ)
    (hδ : 0 ≤ δ) (L : Pool) (hl : 3*(u+k) ≤ h)
    (D : Shared) (hD : Reads k h b (P.eval k) (fun _ r ↦ D r)) :
    |shared k L D - baseline k D| ≤ bill :=
  (differ k L D).trans (adaptive k P hp hδ L hl _ hD)

theorem separate (P : Polynomial ℕ) (hp : RowSwap.Price k u ((queryPoly P).eval k) 1 δ)
    (hδ : 0 ≤ δ) (L : Pool) (hl : 3*(u+k) ≤ l)
    (D : Shared) (hd : ∀ i, Mixture S (D i) (P.eval k)) :
    |independent k L D - baseline k D| ≤ bill := by
  apply uniform_average
  intro w
  let F := fun _ : Coins ↦ D w
  have hh : baseline k F = score idealView (D w) := by
    simp only [baseline,F,Finset.expect_const Finset.univ_nonempty]
  rw [← hh]
  apply observed k P hp hδ L hl F
  exact fixed k (Function.Embedding.refl _) F (fun _ ↦ hd w) fun _ _ ↦ rfl

theorem upper (L : Pool) (D : Shared) :
    |shared k L D - baseline k D| ≤ 𝔼 r, NativeProtocol.realGap k (moved k L r (D r)) := by
  rw [shared,baseline,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect ?_)
  intro r _
  rw [score_moved,NativeProtocol.realGap,moved,shift_ideal]

theorem score_undo (L : Pool) (D : offer) :
    shared k L (undo k L D) = score realView D := by
  simp only [shared,recover,Finset.expect_const Finset.univ_nonempty]

theorem baseline_undo (L : Pool) (D : offer) :
    baseline k (undo k L D) = score idealView D := by
  simp only [baseline,undo,shift_ideal,Finset.expect_const Finset.univ_nonempty]

theorem distance_real (x y z : ℝ) : |abs (x-y) - abs (x-z)| ≤ |z-y| := by
  refine (abs_abs_sub_abs_le _ _).trans_eq ?_
  exact congrArg abs (by abel)

theorem distance (L : Pool) (D : offer) :
    |NativeProtocol.realGap k D - gap k L (undo k L D)| ≤
      |independent k L (undo k L D) - baseline k (undo k L D)| := by
  rw [NativeProtocol.realGap,gap,score_undo,baseline_undo]
  exact distance_real _ _ _

end

end FormalProof4FHE.LWE.GSWOneCircular.SharedShift
